use std::path::{Path, PathBuf};

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::CRATE_DEF_ID;
use rustc_middle::ty::TyCtxt;
use rustc_span::FileName;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, visible_sites};
use crate::diagnostics::{Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let source_map = tcx.sess.source_map();
    let crate_span = tcx.def_span(CRATE_DEF_ID);
    let root_file = source_map.lookup_source_file(crate_span.lo());
    let FileName::Real(real_name) = &root_file.name else {
        return Ok(Vec::new());
    };
    let Some(root_path) = real_name.local_path() else {
        return Ok(Vec::new());
    };
    let Some(root_file_name) = root_path.file_name().and_then(|name| name.to_str()) else {
        return Ok(Vec::new());
    };
    if root_file_name != "lib.rs" && root_file_name != "main.rs" {
        return Ok(Vec::new());
    }
    let Some(root_dir) = root_path.parent() else {
        return Ok(Vec::new());
    };

    let loaded = collect_loaded_sources(source_map, root_dir, root_file_name);
    let uncompiled = find_uncompiled_sources(root_dir, &loaded);
    let orphan_fixtures = find_orphan_fixtures(tcx, root_dir);

    let mut suppressions = FxHashMap::default();
    let mut reports = Vec::new();
    push_crate_reports(
        tcx,
        sources,
        &mut suppressions,
        crate_span,
        "uncompiled-rust-source",
        uncompiled,
        |path| CompilerEvidence::UncompiledRustSource { path },
        &mut reports,
    )?;
    push_crate_reports(
        tcx,
        sources,
        &mut suppressions,
        crate_span,
        "orphan-regression-fixture",
        orphan_fixtures,
        |path| CompilerEvidence::OrphanRegressionFixture { path },
        &mut reports,
    )?;

    Ok(reports)
}

fn collect_loaded_sources(
    source_map: &rustc_span::source_map::SourceMap,
    root_dir: &Path,
    root_file_name: &str,
) -> FxHashSet<PathBuf> {
    let mut loaded: FxHashSet<PathBuf> = FxHashSet::default();
    let files = source_map.files();
    for file in files.iter() {
        if let FileName::Real(real) = &file.name
            && let Some(local) = real.local_path()
        {
            if let Ok(canon) = std::fs::canonicalize(local) {
                loaded.insert(canon);
            }
            loaded.insert(local.to_path_buf());
        }
    }
    let sibling_root = match root_file_name {
        "lib.rs" => root_dir.join("main.rs"),
        "main.rs" => root_dir.join("lib.rs"),
        _ => PathBuf::new(),
    };
    if sibling_root.is_file() {
        collect_mod_tree(&sibling_root, &mut loaded);
    }
    loaded
}

fn find_uncompiled_sources(root_dir: &Path, loaded: &FxHashSet<PathBuf>) -> Vec<String> {
    let mut uncompiled = Vec::new();
    let mut disk_rs = Vec::new();
    collect_rs_files(root_dir, &mut disk_rs);
    for path in disk_rs {
        if let Some(name) = path.file_name().and_then(|name| name.to_str())
            && (name == "lib.rs" || name == "main.rs" || name == "build.rs")
        {
            continue;
        }
        let canon = match std::fs::canonicalize(&path) {
            Ok(canon) => canon,
            Err(_) => path.clone(),
        };
        if !loaded.contains(&path) && !loaded.contains(&canon) {
            let display = match path.strip_prefix(root_dir) {
                Ok(rel) => rel.display().to_string(),
                Err(_) => path.display().to_string(),
            };
            uncompiled.push(display);
        }
    }
    uncompiled
}

fn find_orphan_fixtures(tcx: TyCtxt<'_>, root_dir: &Path) -> Vec<String> {
    let mut orphan_fixtures = Vec::new();
    let regressions_dir = root_dir.join("regressions");
    if !regressions_dir.is_dir() {
        return orphan_fixtures;
    }
    let known_fns: FxHashSet<String> = tcx
        .hir_body_owners()
        .filter_map(|def| tcx.opt_item_name(def).map(|name| name.to_string()))
        .collect();
    let known_paths: Vec<String> = tcx
        .hir_body_owners()
        .map(|def| tcx.def_path_str(def).replace("::", "_"))
        .collect();
    let Ok(entries) = std::fs::read_dir(&regressions_dir) else {
        return orphan_fixtures;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        let matched = known_fns.contains(stem)
            || known_paths.iter().any(|p| p == stem || stem.ends_with(p));
        if !matched {
            let display = match path.strip_prefix(root_dir) {
                Ok(rel) => rel.display().to_string(),
                Err(_) => path.display().to_string(),
            };
            orphan_fixtures.push(display);
        }
    }
    orphan_fixtures
}

#[allow(clippy::too_many_arguments)]
fn push_crate_reports(
    tcx: TyCtxt<'_>,
    sources: &Sources,
    suppressions: &mut FxHashMap<rustc_span::BytePos, shapelint::Suppressions>,
    crate_span: rustc_span::Span,
    rule: &str,
    mut paths: Vec<String>,
    build_evidence: impl Fn(String) -> CompilerEvidence,
    reports: &mut Vec<Located>,
) -> Result<(), LintError> {
    if paths.is_empty() {
        return Ok(());
    }
    let visible = visible_sites(
        tcx,
        sources,
        suppressions,
        rule,
        vec![Site {
            def: CRATE_DEF_ID,
            span: crate_span,
        }],
        |site| *site,
    )?;
    if !visible.is_empty() {
        paths.sort();
        for path in paths {
            reports.push(Located {
                def: CRATE_DEF_ID,
                item_span: crate_span,
                span: crate_span,
                evidence: build_evidence(path),
            });
        }
    }
    Ok(())
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if let Some(name) = path.file_name().and_then(|s| s.to_str())
                && let "target" | "tests" | "benches" | "examples" | "fixtures" | "bin" = name
            {
                continue;
            }
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn collect_mod_tree(root_file: &Path, loaded: &mut FxHashSet<PathBuf>) {
    let mut stack = vec![root_file.to_path_buf()];
    let mut visited = FxHashSet::default();
    while let Some(file) = stack.pop() {
        let canon = match std::fs::canonicalize(&file) {
            Ok(canon) => canon,
            Err(_) => file.clone(),
        };
        if !visited.insert(canon.clone()) {
            continue;
        }
        loaded.insert(canon);
        loaded.insert(file.clone());
        let Ok(text) = std::fs::read_to_string(&file) else {
            continue;
        };
        let Some(parent_dir) = file.parent() else {
            continue;
        };
        let file_stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        let child_dir = match file_stem {
            "lib" | "main" | "mod" => parent_dir.to_path_buf(),
            stem => parent_dir.join(stem),
        };
        for mod_name in declared_out_of_line_mods(&text) {
            let direct = child_dir.join(format!("{mod_name}.rs"));
            if direct.is_file() {
                stack.push(direct);
            }
            let nested = child_dir.join(&mod_name).join("mod.rs");
            if nested.is_file() {
                stack.push(nested);
            }
        }
    }
}

fn declared_out_of_line_mods(text: &str) -> Vec<String> {
    let mut mods = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("//") {
            continue;
        }
        let Some(after_mod) = trimmed
            .strip_prefix("mod ")
            .or_else(|| trimmed.strip_prefix("pub mod "))
            .or_else(|| trimmed.strip_prefix("pub(crate) mod "))
            .or_else(|| trimmed.strip_prefix("pub(super) mod "))
        else {
            continue;
        };
        if let Some(name) = after_mod.strip_suffix(';') {
            let name = name.trim();
            if !name.is_empty()
                && name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                mods.push(name.to_owned());
            }
        }
    }
    mods
}
