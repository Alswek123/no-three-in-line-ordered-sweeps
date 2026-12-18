"""Fresh arithmetic replay. The Lean projects have separate entry points."""
from pathlib import Path
import sys, subprocess
from hashlib import sha256
from tempfile import TemporaryDirectory
root=Path(__file__).resolve().parent
def main():
    if not __debug__:raise RuntimeError('please do not use -O')
    if (root/'SHA256SUMS').is_file():
        entries={}
        for row in (root/'SHA256SUMS').read_text('ascii').splitlines():
            v,f=row.split('  ',1)
            entries[f]=v
        if not entries:raise ValueError('empty manifest')
        for f,v in entries.items():
            if sha256((root/f).read_bytes()).hexdigest()!=v:raise ValueError(f)
        print('PASS file digests',len(entries),flush=True)
    with TemporaryDirectory() as temp:
        chunks=[]
        for file in 'witness angles bins energy edges checks'.split():
            name=file+'.py'
            print('running',name,flush=True)
            line=subprocess.check_output([sys.executable,'-E','-B','-S',str(root/name)],cwd=temp,
                                          text=True,encoding='ascii')
            chunks.append('## '+name+'\n'+line.strip()+'\n')
        if '\n'.join(chunks)!=(root/'results.txt').read_text('ascii'):
            raise ValueError('arithmetic transcript changed')
    print('PASS exact output, including three negative controls')
if __name__=='__main__':main()
