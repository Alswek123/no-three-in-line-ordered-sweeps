"""Add page furniture and an elementary example to the TeX proof.
Run after compiling Counting.tex. Requires reportlab and pypdf.
"""
from pathlib import Path
from io import BytesIO
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

source = PdfReader("Counting.pdf")
if len(source.pages) != 10:
    raise ValueError("Check pagination and the example position")
W,H = map(float, (source.pages[0].mediabox.width,source.pages[0].mediabox.height))
buf = BytesIO()
pdf = Canvas(buf, pagesize=(W,H), invariant=True)
ink="#15394F"
green="#006960"
pale="#D0DEDF"
rust="#A34A29"
L=70.87
R=W-L


def text(x,y,s,size=9,bold=False,color=ink,right=False):
    pdf.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    pdf.setFillColor(HexColor(color))
    (pdf.drawRightString if right else pdf.drawString)(x,H-y,s)


def line(x,y,X,Y,col=pale,width=.65):
    pdf.setStrokeColor(HexColor(col))
    pdf.setLineWidth(width)
    pdf.line(x,H-y,X,H-Y)


def dot(x,y,r,col):
    pdf.setFillColor(HexColor(col))
    pdf.circle(x,H-y,r,fill=1,stroke=0)


def example():
    top=638
    pdf.setFillColor(HexColor("#F0F6F5"))
    pdf.roundRect(L,H-top-118,R-L,118,4,fill=1,stroke=0)
    X,Y=L+18,top+101
    for i in range(7):
        for j in range(7):
            dot(X+15*i,Y-14*j,1.07,"#A4BBBF")
    line(X,Y-7,X+90,Y-49,rust,1)
    for i,j,k,c in [(1,1,"r",green),(6,1,"q",green),(3,2,"x",rust),(5,3,"y",rust)]:
        dot(X+15*i,Y-14*j,3.55,c)
        text(X+15*i+4.7,Y-14*j-3.9,k,9.6,True,c)
    u=L+139
    text(u,top+24,"WHY TWO DRAWS CARRY INFORMATION",9.2,True,green)
    for j,s in enumerate(["The prefix contains r and q. Each of x and y is separately",
                          "legal as a third point. Independent draws could give both,",
                          "but a legal completion cannot. The line through r, x and y",
                          "accounts for a positive part of the information loss."]):
        text(u,top+45+15.2*j,s,10.1)


for i in range(1,11):
    text(L,38,"NO THREE IN LINE" if i==1 else "COUNTING NO-THREE-IN-LINE SETS",8.5,True,ink)
    text(R,38,("OVERVIEW" if i==1 else "FINITE PROOF" if i<=4 else "ANALYTIC REFINEMENT" if i<=9
               else "VERIFICATION") + "   /   14 DEC 2026",8.25,True,green,True)
    line(L,48,R,48)
    if i==1:
        example()
    line(L,786,R,786)
    text(L,804,"Research draft for independent review",8.7,False,ink)
    text(R,804,f"{i:02}   /   10",8.8,True,ink,True)
    pdf.showPage()
pdf.save()
buf.seek(0)
marks=PdfReader(buf)
out=PdfWriter(clone_from=source)
for dst,layer in zip(out.pages,marks.pages,strict=True):
    dst.merge_page(layer)
out.add_metadata({"/Title":"Counting no-three-in-line sets by conditional mutual information",
    "/Subject":"Unrefereed research note with a Lean formalization of the finite bound",
    "/Author":"User-directed research draft prepared by OpenAI Codex",
    "/Producer":"Tectonic, ReportLab and pypdf"})
with Path("Counting-Review.pdf").open('wb') as handle:
    out.write(handle)
doc=PdfReader("Counting-Review.pdf")
if len(doc.outline)!=10 or sum(len(p.annotations or []) for p in doc.pages)<30:
    raise ValueError("missing links")
print("PASS layout",len(doc.pages),"pages")
