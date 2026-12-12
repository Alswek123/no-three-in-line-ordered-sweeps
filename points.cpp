#define main exhaustive_main
#include "fast.cpp"
#undef main

// Read D N X Y U. Output the six-integer lines used by spot.py.
int main(int argc,char **argv){
    if(argc!=2) return 2;
    F.load(argv[1]);
    int d,n,x,y,u;
    while(cin>>d>>n>>x>>y>>u){
        require(d>=1&&d<=8192&&n>=16&&n<=16384);
        require(x>=0&&x<d*F.k&&y>=0&&y<d*F.k&&u>=0&&u<=1);
        Solver s(n);
        cout<<d<<" "<<n<<" "<<x<<" "<<y<<" "<<u<<" "<<s.eval(F.get(x,y,u,d))<<endl;
    }
    return 0;
}
