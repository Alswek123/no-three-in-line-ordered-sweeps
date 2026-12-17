"""Render the height and clock matrices as diagnostic heat maps for the note."""
from pathlib import Path
from struct import pack
from zlib import compress, crc32

from line160 import read
from sectors import table

ROOT = Path(__file__).resolve().parent


def chunk(key, data):
    return pack(">I",len(data)) + key + data + pack(">I",crc32(key+data))


def plot(grid, target, palette):
    n = len(grid)
    low = min(map(min,grid))
    high = max(map(max,grid))

    def colour(x):
        k, s = divmod((x-low)*(len(palette)-1),high-low)
        if k+1 >= len(palette):
            return bytes(palette[-1])
        return bytes(a+(b-a)*s//(high-low) for a,b in zip(palette[k],palette[k+1]))

    data = b"".join(b"\0"+b"".join(colour(grid[x][y]) for x in range(n))
                    for y in reversed(range(n)))
    out = b"\x89PNG\r\n\x1a\n"+chunk(b"IHDR",pack(">IIBBBBB",n,n,8,2,0,0,0))
    out += chunk(b"IDAT",compress(data,9))+chunk(b"IEND",b"")
    (ROOT/target).write_bytes(out)
    print(target,n,low,high)


if __name__ == "__main__":
    k,h,t = read(table)
    plot(h,"heights.png",[(244,249,247),(111,205,184),(24,141,140),(18,87,106),(13,44,70),(7,21,34)])
    plot(t,"clock.png",[(255,246,218),(244,203,122),(219,128,67),(189,77,42),(129,37,46),(62,16,44)])
