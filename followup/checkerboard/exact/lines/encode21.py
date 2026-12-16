"""Regenerate the Lean constants from the diagram and check the file."""
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from math import lcm
import coupling as C
E=[(C.projection(i),C.projection(j)) for i,j in C.links]
M=C.recover(E)
F=[[m/(y-x) for x,y in zip(u,v)] for m,(u,v) in zip(M,E)]
D=lcm(*(x.d for x in M), *(x.d for f in F for x in f))

def integer(a,d):
    x,y,z,h=(a*d).parts()
    assert h==1
    return f'⟨{x+4*y+16*z},{y+8*z},{z}⟩'

def data():
    yield 'import LineTest\n'
    yield '/-! Vertices A through M and links in the order of the diagram. -/\n'
    yield 'namespace Board.Lines\n'
    yield f'def scale : Int := {D}\n'
    for j,v in enumerate(C.vertices):
        x,y=(integer(C.scalar(z),90) for z in v)
        yield f'def p{chr(65+j)} : Vertex := ⟨{x}, {y}⟩'
    yield '\ndef links : List Link := ['
    for i,((a,b),m,f) in enumerate(zip(C.links,M,F)):
        nums=[integer(v,D) for v in [m]+f]
        comma=',' if i<len(M)-1 else ']'
        yield f'  ⟨p{a}, p{b}, '+',\n    '.join(nums)+'⟩'+comma
    yield '''
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

theorem count : links.length = 21 := by decide +kernel

theorem certified : Certificate links scale := by
  constructor <;> decide +kernel

end Board.Lines'''
if __name__=='__main__':
    if (here/'LineData.lean').read_text(encoding='utf8') != '\n'.join(data())+'\n':
        raise ValueError('LineData.lean differs')
    print('PASS 13 endpoints, 21 masses and 84 signed fluxes match LineData.lean')
