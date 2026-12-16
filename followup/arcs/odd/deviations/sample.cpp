// Compare exact prime-order samples with random translates of Haar lattices.
// C++17, standard library only. No fast-math, fixed seeds for reproduction.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <stdexcept>

using I = std::int64_t;
using U = std::uint64_t;
constexpr I q=1000000007LL;
constexpr I runs=1000000;
constexpr double pi=3.14159265358979323846;
constexpr std::array<double,9> timeset={0.5,0.75,1,1.5,2,3,4,6,8};
using Counts=std::array<I,timeset.size()>;

struct Source {
    U state;
    U draw(){
        U z=(state+=0x9e3779b97f4a7c15ULL);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
    U below(U bound){
        U x=0;
        do{x=draw();}while(x<(-bound)%bound);
        return x%bound;
    }
    double unit(){return ((draw()>>12)+0.5)*0x1p-52;}
};

I root(I x){
    if(x<0) throw std::runtime_error("negative discriminant");
    I s=I(std::sqrt(double(x)));
    while(s*s>x) --s;
    while((s+1)*(s+1)<=x) ++s;
    return s;
}

I first_size(I w){
    I n=(w+q-1)/q;
    n+=(w-n)%4;
    for(;n<=q;n+=4){
        I D=(n*q-w)/2;
        I v=n-1-root((n-1)*(n-1)-2*D);
        if(n*v-(3*v*v+1)/2<=D){
            if(3*v>n || n+v>q+4 || n*v-(v*v+1)/2-v<D)
                throw std::runtime_error("construction out of range");
            return n;
        }
        if(v*v>n-4) throw std::runtime_error("invalid gap");
    }
    throw std::runtime_error("no candidate");
}

struct Shift {
    double density, xx, s, co, si, f, g;
    explicit Shift(Source& r){
        density=0.25+0.5*r.unit();
        // dx dy/y^2 on the modular fundamental domain, then a uniform angle.
        double theta=(r.unit()-0.5)*pi/3;
        xx=std::sin(theta);
        s=std::sqrt(std::cos(theta)/r.unit());
        double angle=r.unit()*pi;
        co=std::cos(angle);si=std::sin(angle);
        f=r.unit();g=r.unit();
    }
    bool hit(double T) const {
        double xMax=T/(2*density);
        double radius=xMax+0.5*xMax*xMax;
        // In the unrotated basis, points have coordinates ((i+f+(j+g)xx)/s,(j+g)s).
        I last=I(std::floor(radius/s-g));
        for(I j=I(std::ceil(-radius/s-g));j<=last;++j){
            double Y=(j+g)*s, shift=f+(j+g)*xx;
            I end=I(std::floor(radius*s-shift));
            for(I i=I(std::ceil(-radius*s-shift));i<=end;++i){
                double X=(i+shift)/s;
                double x=X*co-Y*si;
                if(x<=0 || x>xMax) continue;
                double y=X*si+Y*co;
                if((density-.75)*x*x<=y && y<=(density-.25)*x*x) return true;
            }
        }
        return false;
    }
};

int main(){
    for(I p=2;p*p<=q;++p) if(q%p==0) throw std::runtime_error("q not prime");
    constexpr I lo=(q*q+7)/8,hi=3*(q*q)/8;
    Counts observed{},model{};
    Source integers{345961},reals{679132};
    double L=std::cbrt(double(q));
    std::cout<<"q "<<q<<" samples per column "<<runs<<" interval [1/4,3/4]\n";
    for(I m=0;m<runs;++m){
        I w=2*(lo+I(integers.below(U(hi-lo+1))));
        I E=q*first_size(w)-w;
        Shift A(reals);
        for(std::size_t j=0;j<timeset.size();++j)
            if(double(E)>timeset[j]*q*L) ++observed[j];
        for(std::size_t j=0;j<timeset.size();++j){
            if(A.hit(timeset[j])) break;
            ++model[j];
        }
    }
    std::cout<<"t  plane_tail  lattice_tail  t^3*lattice_tail\n";
    for(std::size_t j=0;j<timeset.size();++j){
        double t=timeset[j], p=double(observed[j])/runs,r=double(model[j])/runs;
        std::cout<<std::fixed<<std::setprecision(2)<<t<<"  "<<std::setprecision(6)
                 <<p<<"  "<<r<<"  "<<t*t*t*r<<'\n';
        if(std::abs(p-r)>0.01) throw std::runtime_error("large discrepancy");
    }
    std::cout<<"Asymptotic coefficient "<<7.5/(pi*pi)<<'\n';
}
