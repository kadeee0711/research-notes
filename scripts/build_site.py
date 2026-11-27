#!/usr/bin/env python3
"""Static site generator for kadeee0711/research-notes GitHub Pages."""

from __future__ import annotations

import argparse
import html
import json
import shutil
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


STYLE_CSS = """
:root {
  --bg: #ffffff;
  --fg: #1b1f23;
  --muted: #57606a;
  --border: #d0d7de;
  --surface: #f6f8fa;
  --accent: #0969da;
  --badge-bg: #ddf4ff;
  --badge-fg: #0550ae;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #0d1117;
    --fg: #e6edf3;
    --muted: #8b949e;
    --border: #30363d;
    --surface: #161b22;
    --accent: #58a6ff;
    --badge-bg: #13233a;
    --badge-fg: #79c0ff;
  }
}
* { box-sizing: border-box; }
body {
  margin: 0;
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
  background: var(--bg);
  color: var(--fg);
  line-height: 1.65;
}
main {
  max-width: 920px;
  margin: 0 auto;
  padding: 2.5rem 1.25rem 4rem;
}
header {
  border-bottom: 1px solid var(--border);
  padding-bottom: 1.25rem;
  margin-bottom: 2rem;
}
h1, h2, h3 { line-height: 1.3; margin-top: 1.5rem; }
h1 { font-size: 1.75rem; margin-top: 0; }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
.meta, .muted { color: var(--muted); font-size: 0.94rem; }
.badge {
  display: inline-block;
  padding: 0.15rem 0.55rem;
  border-radius: 999px;
  background: var(--badge-bg);
  color: var(--badge-fg);
  font-size: 0.82rem;
  font-weight: 600;
  margin-right: 0.4rem;
}
.card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 1rem 1.25rem;
  margin: 1rem 0;
}
.actions {
  display: flex;
  flex-wrap: wrap;
  gap: 0.65rem;
  margin: 1rem 0 1.5rem;
}
.btn {
  display: inline-block;
  padding: 0.4rem 0.85rem;
  border: 1px solid var(--border);
  border-radius: 6px;
  background: var(--surface);
  color: var(--fg);
  font-size: 0.9rem;
  font-weight: 500;
}
.btn:hover { border-color: var(--accent); text-decoration: none; }
pre {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 0.85rem 1rem;
  overflow-x: auto;
  font-size: 0.9rem;
}
code { font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace; font-size: 0.9em; }
footer {
  margin-top: 3rem;
  padding-top: 1rem;
  border-top: 1px solid var(--border);
  color: var(--muted);
  font-size: 0.88rem;
}
"""

MATHJAX_HEAD = """<script>
window.MathJax = {
  tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']], displayMath: [['$$', '$$'], ['\\\\[', '\\\\]']] }
};
</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>"""


def esc(val: Any) -> str:
    return html.escape(str(val or ""), quote=True)


def render_shell(*, title: str, head_extra: str, body: str, footer_note: str) -> str:
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{esc(title)}</title>
  {head_extra}
  <style>{STYLE_CSS}</style>
  {MATHJAX_HEAD}
</head>
<body>
  <main>
    {body}
    <footer>{footer_note}</footer>
  </main>
</body>
</html>
"""


def build_paper_page(
    ent: dict[str, Any],
    repo_root: Path,
    out_root: Path,
    base_url: str,
    repo_url: str,
) -> list[str]:
    rel_path = str(ent["rel_path"]).strip("/")
    src_dir = repo_root / rel_path
    dest_dir = out_root / rel_path
    dest_dir.mkdir(parents=True, exist_ok=True)

    page_url = f"{base_url}/{rel_path}/"
    gh_tree_url = f"{repo_url}/tree/main/{rel_path}"

    title = str(ent.get("title") or rel_path)
    author = str(ent.get("author") or "yinghuochong")
    date_str = str(ent.get("date") or "")
    domain = str(ent.get("domain") or "")
    outcome = str(ent.get("outcome") or "Certified Result")
    source = str(ent.get("source") or "")
    source_url = str(ent.get("source_url") or "")
    source_ver = str(ent.get("source_versioned") or "")
    source_author = str(ent.get("source_author") or "")
    source_title = str(ent.get("source_title") or "")
    source_year = str(ent.get("source_year") or "")
    target_conj = str(ent.get("target_conjecture") or "")
    abstract = str(ent.get("abstract") or "")
    scripts = [str(s) for s in (ent.get("verified_scripts") or [])]
    lean_files = [str(f) for f in (ent.get("lean_files") or [])]
    keywords = [str(k) for k in (ent.get("keywords") or [])]

    urls_for_sitemap = [page_url]
    pdf_src = src_dir / "main.pdf"
    pdf_url = ""
    if pdf_src.is_file():
        shutil.copy2(pdf_src, dest_dir / "main.pdf")
        pdf_url = f"{page_url}main.pdf"
        urls_for_sitemap.append(pdf_url)

    title_parts = [title]
    if source_author and source:
        title_parts.append(f"({source_author}, {source}")
        if target_conj:
            title_parts[-1] += f", {target_conj})"
        else:
            title_parts[-1] += ")"
    html_title = " ".join(title_parts)

    desc_pieces = [outcome]
    if source_author or source or target_conj:
        ref_str = " ".join(x for x in [source_author, source_ver or source, target_conj] if x)
        desc_pieces.append(f"for {ref_str}")
    if source_title:
        desc_pieces.append(f"({source_title})")
    if abstract:
        desc_pieces.append("— " + abstract[:220])
    meta_desc = " ".join(desc_pieces)[:320]

    meta_tags = [
        f'<link rel="canonical" href="{esc(page_url)}">',
        f'<meta name="description" content="{esc(meta_desc)}">',
        f'<meta property="og:type" content="article">',
        f'<meta property="og:title" content="{esc(html_title)}">',
        f'<meta property="og:description" content="{esc(meta_desc)}">',
        f'<meta property="og:url" content="{esc(page_url)}">',
        f'<meta name="citation_title" content="{esc(title)}">',
        f'<meta name="citation_author" content="{esc(author)}">',
    ]
    if date_str:
        meta_tags.append(f'<meta name="citation_publication_date" content="{esc(date_str)}">')
    if pdf_url:
        meta_tags.append(f'<meta name="citation_pdf_url" content="{esc(pdf_url)}">')
    if keywords:
        meta_tags.append(f'<meta name="keywords" content="{esc(", ".join(keywords))}">')

    target_line = ""
    if source_author or source_title:
        head = ", ".join(x for x in [esc(source_author) if source_author else "", f"<em>{esc(source_title)}</em>" if source_title else ""] if x)
        yr = f" ({esc(source_year)})" if source_year else ""
        target_line = f"{head}{yr}"
    source_link_html = (
        f'<a href="{esc(source_url)}">{esc(source)}</a>' if source_url else f"<code>{esc(source)}</code>"
    )
    if source_ver and source_ver != source:
        source_link_html += f" (<code>{esc(source_ver)}</code>)"
    if target_conj:
        source_link_html += f" — {esc(target_conj)}"

    actions = [f'<a class="btn" href="{esc(gh_tree_url)}">View Source &amp; Scripts on GitHub</a>']
    if pdf_url:
        actions.insert(0, f'<a class="btn" href="main.pdf">Download PDF (main.pdf)</a>')
    if source_url:
        actions.append(f'<a class="btn" href="{esc(source_url)}">Target Paper ({esc(source)})</a>')

    verify_blocks = []
    if scripts:
        cmds = "\n".join(f"python3 {s}" for s in scripts)
        verify_blocks.append(f"<h3>Exact Verification (Python 3)</h3><pre><code>{esc(cmds)}</code></pre>")
    if lean_files:
        lean_desc = ", ".join(f"<code>{esc(lf)}</code>" for lf in lean_files)
        verify_blocks.append(
            f"<h3>Formal Verification (Lean 4 + Mathlib)</h3>"
            f"<pre><code>lake exe cache get &amp;&amp; lake build</code></pre>"
            f"<p class=\"meta\">Formalized modules: {lean_desc}</p>"
        )

    body = f"""
    <p class="meta"><a href="{esc(base_url)}/">&larr; All Research Notes</a></p>
    <header>
      <div>
        <span class="badge">{esc(outcome)}</span>
        <span class="badge">{esc(domain)}</span>
        <span class="meta">{esc(date_str)}</span>
      </div>
      <h1>{esc(title)}</h1>
      <p class="meta">Author: <strong>{esc(author)}</strong></p>
    </header>

    <div class="card">
      <div><strong>Target / Primary Source:</strong> {source_link_html}</div>
      {"<div><strong>Target Paper:</strong> " + target_line + "</div>" if target_line else ""}
    </div>

    <div class="actions">
      {"".join(actions)}
    </div>

    <h2>Abstract</h2>
    <p>{esc(abstract) if abstract else "See PDF and repository files for full details."}</p>

    <h2>Independent Verification</h2>
    {"".join(verify_blocks) if verify_blocks else "<p class='meta'>See repository files for verification details.</p>"}
    """

    html_str = render_shell(
        title=html_title,
        head_extra="\n  ".join(meta_tags),
        body=body,
        footer_note=f'Hosted via GitHub Pages from <a href="{esc(repo_url)}">{esc(repo_url)}</a>.',
    )
    (dest_dir / "index.html").write_text(html_str, encoding="utf-8")
    return urls_for_sitemap


def build_index_page(
    entries: list[dict[str, Any]],
    out_root: Path,
    base_url: str,
    repo_url: str,
) -> None:
    cards: list[str] = []
    for ent in entries:
        rel_path = str(ent["rel_path"]).strip("/")
        title = str(ent.get("title") or rel_path)
        date_str = str(ent.get("date") or "")
        domain = str(ent.get("domain") or "")
        outcome = str(ent.get("outcome") or "Certified Result")
        source = str(ent.get("source") or "")
        source_author = str(ent.get("source_author") or "")
        source_ver = str(ent.get("source_versioned") or "")
        target_conj = str(ent.get("target_conjecture") or "")
        source_title = str(ent.get("source_title") or "")
        pdf_link = f' · <a href="{esc(rel_path)}/main.pdf">PDF</a>' if ent.get("has_pdf") else ""
        target_summary = " · ".join(x for x in [source_author, source_ver or source, target_conj] if x)
        cards.append(
            f"""<article class="card">
  <div>
    <span class="badge">{esc(outcome)}</span>
    <span class="badge">{esc(domain)}</span>
    <span class="meta">{esc(date_str)}</span>
  </div>
  <h3><a href="{esc(rel_path)}/">{esc(title)}</a></h3>
  {"<p class='meta'><strong>Target:</strong> " + esc(target_summary) + (f" — <em>{esc(source_title)}</em>" if source_title else "") + "</p>" if target_summary else ""}
  <p class="meta"><a href="{esc(rel_path)}/">Details &amp; Abstract</a>{pdf_link} · <a href="{esc(repo_url)}/tree/main/{esc(rel_path)}">GitHub Files</a></p>
</article>"""
        )

    meta_tags = [
        f'<link rel="canonical" href="{esc(base_url)}/">',
        '<meta name="description" content="Verified mathematical and physics conjecture resolutions, counterexamples, and Lean 4 formal proofs.">',
        '<meta property="og:type" content="website">',
        '<meta property="og:title" content="Research Notes &amp; Conjecture Resolutions">',
        f'<meta property="og:url" content="{esc(base_url)}/">',
    ]
    body = f"""
    <header>
      <h1>Research Notes &amp; Conjecture Resolutions</h1>
      <p class="meta">Verified mathematical and physics conjecture resolutions, counterexamples, and machine-checked proofs with standalone exact verification scripts, Lean 4 certificates, and LaTeX source.</p>
      <div class="actions">
        <a class="btn" href="{esc(repo_url)}">GitHub Repository</a>
      </div>
    </header>
    <h2>Published Notes ({len(entries)})</h2>
    {"".join(cards)}
    """
    html_str = render_shell(
        title="Research Notes & Conjecture Resolutions",
        head_extra="\n  ".join(meta_tags),
        body=body,
        footer_note=f'Generated automatically from <code>index.json</code> · <a href="{esc(repo_url)}">{esc(repo_url)}</a>.',
    )
    (out_root / "index.html").write_text(html_str, encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Build static GitHub Pages site from index.json.")
    parser.add_argument("--out", default="_site", help="Output directory")
    parser.add_argument("--base-url", default="https://kadeee0711.github.io/research-notes")
    parser.add_argument("--repo-url", default="https://github.com/kadeee0711/research-notes")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    out_root = Path(args.out)
    if not out_root.is_absolute():
        out_root = repo_root / out_root
    base_url = args.base_url.rstrip("/")
    repo_url = args.repo_url.rstrip("/")

    if out_root.exists():
        shutil.rmtree(out_root)
    out_root.mkdir(parents=True, exist_ok=True)
    (out_root / ".nojekyll").write_text("", encoding="utf-8")

    entries = json.loads((repo_root / "index.json").read_text(encoding="utf-8"))
    if not isinstance(entries, list):
        raise ValueError("index.json must contain a JSON array")

    sitemap_urls = [f"{base_url}/"]
    for ent in entries:
        sitemap_urls.extend(build_paper_page(ent, repo_root, out_root, base_url, repo_url))

    build_index_page(entries, out_root, base_url, repo_url)

    lastmod = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    url_nodes = "\n".join(
        f"  <url><loc>{esc(u)}</loc><lastmod>{lastmod}</lastmod></url>" for u in sitemap_urls
    )
    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{url_nodes}\n"
        "</urlset>\n"
    )
    (out_root / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")
    (out_root / "robots.txt").write_text(
        f"User-agent: *\nAllow: /\n\nSitemap: {base_url}/sitemap.xml\n",
        encoding="utf-8",
    )
    print(f"Built {len(entries)} entries -> {out_root} ({len(sitemap_urls)} URLs in sitemap)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
