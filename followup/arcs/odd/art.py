"""Apply running heads to the typeset paper."""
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
            text(c,w-margin,h-49,'Odd secants of q + 2 points in a finite projective plane',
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
                      '/Title':'Odd secants of q + 2 points in a finite projective plane',
                      '/Subject':'A proposed proof of Conjecture 11 of Balister, Bollobas, Furedi and Thompson.'})
    with Path(dst).open('wb') as f:
        out.write(f)


if __name__=='__main__':
    if len(sys.argv)!=3:
        raise SystemExit('Pass input and output PDF filenames to art.py.')
    pages(sys.argv[1],sys.argv[2])
