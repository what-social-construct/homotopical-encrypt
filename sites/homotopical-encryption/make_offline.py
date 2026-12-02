"""Build a portable reading copy from the static site without a web server."""
import base64
import re
from pathlib import Path

root = Path(__file__).resolve().parent
dist = root / "dist"


def data_url(path, mime):
    data = base64.b64encode(path.read_bytes()).decode("ascii")
    return f"data:{mime};base64,{data}"


page = (dist / "index.html").read_text()
page = re.sub(r'<img src="([\w-]+\.png)"',
              lambda m: '<img src="' + data_url(dist / m[1], "image/png") + '"', page)
style = (dist / "style.css").read_text()
style = re.sub(r"url\((fonts/[^)]+)\)",
               lambda m: "url(" + data_url(dist / m[1], "font/woff") + ")", style)
page = page.replace('<link rel="stylesheet" href="style.css">', f"<style>{style}</style>")
page = re.sub(r'<link rel="preload"[^>]+>', "", page)

# The static page uses ES modules. Inline their absolute data URLs so that
# opening the copy through file:// requires no cross-origin file fetches.
app = (dist / "app.js").read_text()
for filename in ("terms.js", "projection.js", "fold.js", "distance.js", "one-bit.js"):
    app = app.replace("./" + filename, data_url(dist / filename, "text/javascript"))
page = page.replace('<script type="module" src="app.js"></script>',
                    '<script type="module">' + app + '</script>')
paper = base64.b64encode((dist / "paper-1.pdf").read_bytes()).decode("ascii")
paper_script = """<script>
const pdfBytes = Uint8Array.from(atob(document.getElementById("pdf-data").textContent),
  char => char.charCodeAt(0));
const paperUrl = URL.createObjectURL(new Blob([pdfBytes], {type:"application/pdf"}));
for (const link of document.querySelectorAll('a[href="paper-1.pdf"], a[href^="paper-1.pdf#"]')) {
  link.href = paperUrl + link.hash;
}
</script>"""
licenses = "\n".join(path.read_text(errors="replace") for path in sorted((dist / "fonts").glob("*License.txt")))
extra = (f'<script id="pdf-data" type="application/octet-stream">{paper}</script>'
         + paper_script + '<script type="text/plain" id="font-licenses">' + licenses + '</script>')
page = page.replace("</body>", extra + "</body>")
(root / "Explainer.html").write_text(page)

