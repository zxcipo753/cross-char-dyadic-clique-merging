// Independent checks using Pascal tables, polynomial coefficients, and direct word enumeration.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#include <gmpxx.h>

using Row = std::vector<int>;
using Matrix = std::vector<Row>;
using Count = std::uint64_t;

int mod(int x, int p) { return (x % p + p) % p; }
void report(const char* s, Count n) { std::cout << s << ' ' << n << '\n'; }

struct Pascal {
    int p;
    Matrix rows;
    explicit Pascal(int prime) : p(prime), rows(1, Row{1}) {}
    int operator()(int n, int k) {
        if (k<0 || k>n) return 0;
        while (int(rows.size())<=n) {
            const Row& a=rows.back();
            Row b(a.size()+1,1);
            for (int j=1;j<int(a.size());++j) b[j]=(a[j-1]+a[j])%p;
            rows.push_back(std::move(b));
        }
        return rows[n][k];
    }
};

int matrix_rank(const Matrix& matrix, int p) {
    std::map<int,Row> basis;
    for (Row row : matrix) {
        for (const auto& [j,b] : basis) {
            int a=row[j];
            for (int l=0;l<int(row.size());++l) row[l]=mod(row[l]-a*b[l],p);
        }
        auto live=std::find_if(row.begin(),row.end(),[](int x){return x!=0;});
        if (live==row.end()) continue;
        int j=int(live-row.begin()), inverse=1;
        while (row[j]*inverse%p!=1) ++inverse;
        for (auto& x:row) x=x*inverse%p;
        basis.emplace(j,std::move(row));
    }
    return int(basis.size());
}

void check_lucas() {
    Count count=0;
    for (int p:{2,3,5,7}) {
        Pascal b(p);
        for(int w=p;w<=27;w*=p) for(int r=0;r<2*w;++r) for(int x=0;x<=3*w+2;++x) {
            int shifted=x+mod(-r,w)+w-1;
            int digits=shifted, k=w-1, f=1;
            while(k) { f=f*b(digits%p,k%p)%p; digits/=p; k/=p; }
            assert(f==b(shifted,w-1) && f==int(x%w==r%w));
            if(p!=2) assert((f && (x-r)%2==0)==(x%(2*w)==r%(2*w)));
            ++count;
        }
    }
    report("lucas",count);
}

void check_sets() {
    Count count=0;
    for(int n=0;n<=5;++n) for(auto [p,w]: std::vector<std::pair<int,int>>{{2,4},{3,3},{3,9},{5,5}}) {
        Pascal b(p), exact(99991);
        int m=1<<n, h=w-1, width=0;
        for(int i=0;i<=h;++i) width+=exact(n,i);
        Matrix mat(m,Row(m));
        for(int a=0;a<m;++a) for(int v=0;v<m;++v) {
            int r=(3*v+2)%(2*w), c=h+mod(-r,w), common=std::popcount(unsigned(a&v));
            int val=0;
            // Enumerate subsets of the intersection directly.
            int subset=a&v;
            while(true) {
                val=(val+b(c,h-std::popcount(unsigned(subset))))%p;
                if(subset==0) break;
                subset=(subset-1)&a&v;
            }
            assert(val==b(common+c,h)); mat[a][v]=val; ++count;
        }
        assert(matrix_rank(mat,p)<=width);
        int power=1;for(int i=0;i<h;++i) power*=n+1;
        assert(width<=power);
    }
    report("cross_intersections",count);
}

void check_exact_flags() {
    Count count=0;
    for(int n=0;n<6;++n) for(auto [p,w]:std::vector<std::pair<int,int>>{{2,4},{3,3},{3,9},{5,5}}) {
        Pascal coefficients(p);
        int size=1<<n;
        for(int r=0;r<w;++r){
            Matrix matrix(size,Row(size));
            int live=0;
            for(int a=0;a<size;++a){
                int deg=std::popcount(unsigned(a));
                if(deg<w && coefficients(w-1+mod(-r,w),w-1-deg)!=0) ++live;
                for(int b=0;b<size;++b)
                    matrix[a][b]=int(std::popcount(unsigned(a&b))%w==r);
            }
            assert(matrix_rank(matrix,p)==live); ++count;
        }
    }
    report("exact_boolean_ranks",count);
}
Row product_truncated(const Row& a, const Row& b, int h, int p) {
    Row c(h+1);
    for(int i=0;i<=h;++i) for(int j=0;i+j<=h;++j) c[i+j]=(c[i+j]+a[i]*b[j])%p;
    return c;
}
void check_boxes() {
    Count count=0;
    for(auto [p,w]:std::vector<std::pair<int,int>>{{2,4},{3,3},{3,9},{5,5}}) {
        Pascal b(p); int h=w-1;
        for(int u=0;u<w;++u) for(int v=0;v<w;++v) for(int r:{0,1,w-1}) {
            Row f(h+1),g(h+1),start(h+1);
            for(int t=0;t<=h;++t) {
                f[t]=t?b(u,t):0; g[t]=t?b(v,t):0;
                start[t]=b(h+mod(-r,w),t);
            }
            Matrix coeff(w,Row(w));
            Row row=start;
            for(int i=0;i<w;++i) {
                Row col=row;
                for(int j=0;i+j<w;++j) {
                    coeff[i][j]=col[h];col=product_truncated(col,g,h,p);
                }
                row=product_truncated(row,f,h,p);
            }
            for(int x=0;x<w;++x) for(int y=0;y<w;++y) {
                int s=0;
                for(int i=0;i<=x;++i) for(int j=0;j<=std::min(y,h-i);++j)
                    s=(s+b(x,i)*b(y,j)*coeff[i][j])%p;
                assert(s==int((u*x+v*y)%w==r)); ++count;
            }
        }
    }
    report("integer_box_features",count);
}
mpz_class power(unsigned base,unsigned exponent) {
    mpz_class out;mpz_ui_pow_ui(out.get_mpz_t(),base,exponent);return out;
}
mpz_class loss(int r,int t) { return power(t,2*t)*power(r,t*(2*t-1)); }
void check_constants() {
    Count count=0;
    for(unsigned h=1;h<=128;++h) {
        unsigned L=std::bit_width(h);
        std::vector<mpz_class> factors, group_factors, paired;
        for(int t=1;t<=32;t*=2) { factors.push_back(loss(h,t)); group_factors.push_back(4*t*t*loss(h*h,t)); mpz_class pairs=1;for(int j=1;j<2*t;j+=2)pairs*=j; paired.push_back(pairs*power(h,t*(2*t-1))); }
        for(unsigned a=0;a<=256;++a) {
            unsigned best=1000000, group_best=1000000, pair_best=1000000;
            for(unsigned j=0;j<factors.size();++j) {
                mpz_class rhs=factors[j]<<a;
                unsigned exponent=unsigned(mpz_sizeinbase(rhs.get_mpz_t(),2)-1);
                best=std::min(best,exponent/(1u<<j));
                mpz_class pv=paired[j]<<a;pair_best=std::min(pair_best,unsigned(mpz_sizeinbase(pv.get_mpz_t(),2)-1)/(1u<<j));
                if(j<5){mpz_class gr=group_factors[j]<<a;group_best=std::min(group_best,unsigned(mpz_sizeinbase(gr.get_mpz_t(),2)-1)/(1u<<j));}
            }
            assert(pair_best*pair_best<=10*std::max(a,L)*L);
            assert(group_best*group_best<=196*std::max(a,L)*L);
            assert(best*best<=10*std::max(a,L)*L); ++count;
        }
    }
    report("integer_log_grid",count);
}
void check_energies() {
    Count count=0;
    for(int code=0;code<4096;++code) {
        int value=code; Matrix u(3,Row(3)), z=u;
        for(int i=0;i<3;++i) for(int j=0;j<3;++j) {
            if(i==j){u[i][j]=z[i][j]=1;continue;}
            int digit=value%4;value/=4;
            u[i][j]=digit>=2?digit-1:0;z[i][j]=digit==1;
        }
        int h=matrix_rank(u,3), b=matrix_rank(z,2), words=1;
        int support=0;for(const auto& row:u)for(int x:row)support+=x!=0;
        assert(9<=h*support);
        for(int k=1;k<=4;++k) {
            words*=3;std::array<int,8> freq{};
            for(int w=0;w<words;++w) {
                int rest=w; std::array<int,3> total{};
                for(int j=0;j<k;++j) {
                    const Row& term=z[rest%3];rest/=3;
                    for(int l=0;l<3;++l) total[l]=(total[l]+term[l])%2;
                }
                ++freq[total[0]+2*total[1]+4*total[2]];
            }
            int energy=std::inner_product(freq.begin(),freq.end(),freq.begin(),0);
            int t=int(std::bit_ceil(unsigned(k)));
            assert(words*words<=(1<<b)*energy && energy<=loss(h,t)*words);
            int base=0;
            for(int j=0;j<8;++j){
                int imbalance=3-2*std::popcount(unsigned(j));
                int moment=1;for(int i=0;i<2*t;++i)moment*=imbalance;
                base+=moment;
            }
            assert(energy*power(3,t-k)<=power(h,t*(2*t-1))*(base/8));
            if(k==1) assert(energy<=3*h);
            ++count;
        }
    }
    report("directed_energy_orders",count);
}
void check_special_constants() {
    Count count=0;
    for(unsigned d=0;d<=128;++d){
        unsigned L=std::bit_width(1+d*(d+1)/2);
        assert(10*std::max(d,L)*L<=20*(d+1)*std::bit_width(d+1));
        mpz_class width=0, b;
        for(unsigned i=0;i<=16;++i){
            mpz_bin_uiui(b.get_mpz_t(),d,i);width+=b;
            unsigned l=unsigned(mpz_sizeinbase(width.get_mpz_t(),2));
            assert(10*std::max(d,l)*l<=10*(d+1)*(i*std::bit_width(d+1)+1));++count;
        }
    }
    report("specialized_constants",count);
}
void check_prime_flags() {
    Count count=0;Pascal choices(99991);
    for(int p:{2,3,5,7})for(int d:{1,2,3}){
        int size=1;for(int i=0;i<d;++i) size*=p;
        if(size>140)continue;
        Matrix matrix(size,Row(size));
        for(int i=0;i<size;++i)for(int j=0;j<size;++j){
            int x=i,y=j, dot=0;
            for(int l=0;l<d;++l){dot+=x%p*(y%p);x/=p;y/=p;}
            int f=1;for(int e=0;e<p-1;++e)f=(f*dot)%p;
            matrix[i][j]=mod(1-f,p);++count;
        }
        assert(matrix_rank(matrix,p)==1+choices(d+p-2,p-1));
    }
    report("exact_prime_entries",count);
}
void check_residues() {
    Count count=0;
    for(int p:{2,3,5,7,11})for(int q:{2,3,5,7,11})if(p!=q)
        for(int c=1;c<q;++c){
            int kept=0;
            for(int a=0;a<p;++a)for(int b=0;b<q;++b)if(a!=0||b==c){
                int v=b;while(v%p!=a)v+=q;
                assert(v>0 && v<p*q && (v%p!=0 || mod(c-v,q)==0));++kept;
            }
            assert(kept==(p-1)*q+1);count+=kept;
        }
    report("crt_residues",count);
}
void check_basis_moments(){
    Count count=0;
    for(int n=1;n<=6;++n){
        std::map<int,std::map<Row,Count>> walks;
        for(int p:{0,2,3,5,7})walks[p][Row(n)]=1;
        Count pairing=1, fac=1, size=1;
        for(int t=1;t<=7;++t){
            pairing*=2*t-1;fac*=t;size*=n;
            std::map<int,Count> moments;
            for(int p:{0,2,3,5,7}){
                std::map<Row,Count> next;
                for(auto const& [a,c]:walks[p])for(int i=0;i<n;++i){
                    Row b=a; ++b[i];if(p)b[i]%=p;next[b]+=c;
                }
                walks[p]=std::move(next);
                for(auto const& [a,c]:walks[p])moments[p]+=c*c;
                ++count;
            }
            assert(moments[2]<=pairing*size && moments[0]<=fac*size);
            for(auto [p,v]:moments){assert(v<=moments[2]);if(p>t)assert(v==moments[0]);}
        }
    }
    report("basis_moments",count);
}
void check_witnesses() {
    Matrix base{{1,1,1},{1,-1,-1},{1,1,-1},{1,-1,1}};
    Count n=0;
    for(int m:{12,15,30}) {
        auto v=base;
        for(auto& row:v) for(auto& a:row) a=mod(a*(m/3),m);
        for(int l=0;l<3;++l) assert(mod(v[0][l]+v[1][l]-v[2][l]-v[3][l],m)==0);
        for(int i=0;i<4;++i) for(int j=0;j<4;++j) {
            int dot=std::inner_product(v[i].begin(),v[i].end(),v[j].begin(),0)%m;
            assert(dot%(m/3)==0 && dot%3==(i==j?0:i/2==j/2?2:1));
            if(i!=j) assert(dot%3==mod((i<2?1:-1)*(j<2?-1:1),3));
            ++n;
        }
    }
    report("obstruction_entries",n);
    n=0;
    for(auto [m,b]:std::vector<std::pair<int,int>>{{12,4},{15,5},{30,5}}) {
        int c=m/b;
        Matrix a{{0,2,1,1},{2,0,1,1},{1,1,0,2},{1,1,2,0}};
        for(int j=0;j<4;++j) {
            assert(c*(a[0][j]+a[1][j]-a[2][j]-a[3][j])%m==0);
            for(int i=0;i<4;++i) {
                int dot=c*a[i][j];
                assert(dot%c==0 && (dot%m==0)==(i==j));++n;
            }
        }
    }
    report("reverse_obstruction_entries",n);
    Matrix u{{1,1,0},{0,1,1},{1,0,1}}, s=u;
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)s[i][j]*=u[j][i];
    assert(matrix_rank(u,2)==2 && matrix_rank(s,2)==3);
    const int p=1009; for(int t=2;t*t<=p;++t) assert(p%t);
    n=0;
    for(int i=-1;i<p;++i)for(int j=-1;j<p;++j){
        int a=i<0?0:1,b=i<0?1:i,c=j<0?0:1,d=j<0?1:j;
        assert(((a*d-b*c)%p==0)==(i==j));++n;
    }
    report("projective_entries",n); n=0;
    for(int d:{2,3}) {
        int width=2*d*d, size=d*d*d*d;
        Matrix U(2*width,Row(2*width,1));
        for(int l=0;l<width;++l)for(int r=0;r<width;++r){
            int i=l/(d*d),j=r/(d*d);
            Row left(4*d),right(4*d);
            for(int k=0;k<2;++k){
                int a=k==0?l%d:(l/d)%d, b=k==0?r%d:(r/d)%d;
                left[(2*i+k)*d+a]=1;right[(2*k+j)*d+b]=1;
            }
            int dot=std::inner_product(left.begin(),left.end(),right.begin(),0);
            U[l][width+r]=U[width+r][l]=dot;
        }
        assert(matrix_rank(U,2)<=8*d+2 && matrix_rank(U,3)<=8*d+2);
        for(int a=0;a<size;++a)for(int b=0;b<size;++b){
            int x=a,y=b;Row av(4),bv(4);
            for(int k=0;k<4;++k){av[k]=x%d;bv[k]=y%d;x/=d;y/=d;}
            int val=1;
            for(int i=0;i<2;++i)for(int j=0;j<2;++j)
                val*=U[i*d*d+av[2*i]+d*av[2*i+1]][width+j*d*d+bv[j]+d*bv[2+j]];
            assert(val==(a==b));++n;
        }
    }
    report("merge_rank_entries",n);
}
int main() {
    check_lucas();check_sets();check_exact_flags();check_boxes();check_constants();check_special_constants();check_prime_flags();check_residues();check_energies();check_basis_moments();check_witnesses();
}
