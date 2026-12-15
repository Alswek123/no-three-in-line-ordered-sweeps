"""Create the secant illustration and optional running heads with ReportLab."""
from io import BytesIO
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ink, deep, rust = '#132b45', '#006263', '#a34a16'
muted, line, pale = '#3f5c6c', '#c4d7da', '#f4f9f9'


def text(c, x, y, s, face='Helvetica', size=9, col=ink, align='left'):
    c.setFont(face, size)
    c.setFillColor(HexColor(col))
    {'center': c.drawCentredString, 'left': c.drawString,
     'right': c.drawRightString}[align](x, y, s)


def segment(c, x, y, xx, yy, col=line, width=0.55):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)
    c.line(x, y, xx, yy)


def tag(c, x, y, name, col=ink, size=12):
    text(c, x, y, name[0], 'Times-Italic', size, col)
    if name[-1].isdigit():
        text(c, x+size*0.45, y-2, name[-1], 'Times-Roman', size*0.71, col)
    elif name[-1]=="'":
        text(c, x+size*0.42, y+1, "'", 'Times-Roman', size, col)


def point(c, x, y, col, square=False):
    c.setFillColor(HexColor(col))
    c.setStrokeColor(HexColor('#ffffff'))
    c.setLineWidth(0.9)
    if square:
        c.rect(x-3.8, y-3.8, 7.6, 7.6, stroke=1, fill=1)
    else:
        c.circle(x, y, 4.1, stroke=1, fill=1)


def diagram(path):
    c = Canvas(str(path), pagesize=(432, 204), invariant=True)
    c.setAuthor('OpenAI Codex')
    c.setTitle('The fourth output and two copies of the cycle')
    c.setFillColor(HexColor(pale))
    c.rect(0, 0, 432, 204, stroke=0, fill=1)
    segment(c, 0, 203, 432, 203, deep, 1.5)
    segment(c, 214, 14, 214, 188)
    for off, title, subtitle in [
        (15, 'A    One cycle', 'Each edge records one collinear triple.'),
        (229, 'B    Two cycles, three shared outputs', 'Only the three marked outputs are shared.')]:
        text(c, off, 180, title, 'Helvetica-Bold', 10.3, ink)
        text(c, off, 165, subtitle, 'Helvetica', 8.5, muted)
    pts = [(43, 126), (153, 137), (176, 55), (64, 42)]
    for i in range(4):
        x, y = pts[i]
        a, b = pts[(i+1) % 4]
        color = deep if i<3 else rust
        segment(c, x, y, a, b, color, 1.35)
        u, v = (x+a)/2, (y+b)/2
        point(c, u, v, color, True)
        dx, dy = [(-4, 8), (8, -2), (-5, -14), (-13, -2)][i]
        tag(c, u+dx, v+dy, ('z'+str(i+1)) if i<3 else 'z', color)
    for i, (x,y) in enumerate(pts):
        point(c, x, y, ink)
        dx, dy = [(-17, 1), (7, 1), (7, -4), (-17, -3)][i]
        tag(c, x+dx, y+dy, 'x'+str(i))
    text(c, 109, 88, 'W', 'Times-Italic', 16, ink, 'center')
    text(c, 109, 72, 'four inputs on X', 'Helvetica', 8, muted, 'center')
    text(c, 15, 13, 'The closing output is marked in orange.', size=8, col=muted)
    for x0, x1, name in [(255, 280, 'z'), (393, 368, "z'")]:
        segment(c, x0, 91, x1, 91, rust, 1.35)
        for yy in [132, 91, 50]:
            segment(c, x1, 91, 324, yy, deep, 1.15)
        point(c, x0, 91, rust, True)
        tag(c, x0-14 if x0<324 else x0+7, 88, name, rust)
        c.setFillColor(HexColor(ink))
        c.circle(x1, 91, 13, stroke=0, fill=1)
        tag(c, x1-6.7, 87.5, 'W', '#ffffff', 13.2)
        if x1>324:
            text(c, x1+5, 91, "'", 'Times-Roman', 10, '#ffffff')
    for i, yy in enumerate([132,91,50]):
        point(c, 324, yy, deep, True)
        tag(c, 320, yy+8, 'z'+str(i+1), deep, 11)
    text(c, 229, 13, 'Fixing z and its partner leaves three parameters.', size=8, col=muted)
    c.showPage()
    c.save()


def pages(src, dst):
    from pypdf import PdfReader, PdfWriter
    reader = PdfReader(str(src))
    out = PdfWriter(clone_from=reader)
    total = len(reader.pages)
    data = BytesIO()
    w = float(reader.pages[0].mediabox.width)
    h = float(reader.pages[0].mediabox.height)
    c = Canvas(data, pagesize=(w,h), invariant=True)
    margin = 28*72/25.4
    for j in range(1,total+1):
        if j>1:
            text(c,margin,h-49,'FINITE GEOMETRY', 'Helvetica-Bold',8,deep)
            text(c,w-margin,h-49,'Arcs on plane curves and a four-cycle of secants',
                 'Helvetica',8,muted,'right')
            segment(c,margin,h-57,w-margin,h-57)
        segment(c,margin,53,w-margin,53)
        text(c,margin,37,'RESEARCH DRAFT     /     15 DECEMBER 2026','Helvetica',7.5,muted)
        text(c,w-margin,37,f'{j:02}    /    {total:02}','Helvetica-Bold',8,ink,'right')
        c.showPage()
    c.save()
    data.seek(0)
    heads = PdfReader(data)
    for k, page in enumerate(out.pages):
        page.merge_page(heads.pages[k])
    out.add_metadata({'/Author':'OpenAI Codex, user-directed research',
                      '/Title':'Arcs on plane curves and a four-cycle of secants',
                      '/Subject':'Finite geometry. Proposed proof for review.'})
    with Path(dst).open('wb') as f:
        out.write(f)


if __name__=='__main__':
    if len(sys.argv)==1:
        diagram(Path(__file__).with_name('secants.pdf'))
    elif len(sys.argv)==3:
        pages(sys.argv[1], sys.argv[2])
    else:
        raise SystemExit('Run art.py without arguments, or pass the input and final PDFs.')
