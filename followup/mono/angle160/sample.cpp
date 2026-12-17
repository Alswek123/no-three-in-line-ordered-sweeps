// Reproduce single-pivot scores from the same scorer as the exhaustive code.
#define main angular_full_cover
#include "sector.cpp"
#undef main

int main(int argc, char**argv){
    require(argc==3,"usage: sample m160.dat sample.txt");
    F.load(argv[1]);
    ifstream in(argv[2]);
    int d,n,x,y,u;
    I score;
    require(bool(in),"samples");
    int seen=0;
    while(in>>d>>n>>x>>y>>u>>score){
        require(d>=1&&d<=8192&&n>=16&&n<=32768,"scale");
        require(x>=0&&y>=0&&x<F.k*d&&y<F.k*d&&u>=0&&u<=1,"point");
        Solver solver(n);
        I value=solver.eval(F.get(x,y,u,d));
        cout<<d<<" "<<n<<" "<<x<<" "<<y<<" "<<u<<" "<<value<<endl;
        if(score>=0)require(value==score,"sample mismatch");
        seen++;
    }
    require(seen>0&&in.eof(),"no data or invalid format");
    return 0;
}
