// Scalar ternary coordinates. Clique words are generated directly; the terminal
// count uses only clique sizes and multinomial coefficients modulo three.
#define main previous_order_counter_main
#include "../../round5/src/orders.cpp"
#undef main
#include <algorithm>
#include <bit>
#include <cstdint>
#include <functional>
using Count = std::int64_t;
using Histogram = std::map<std::string,Count>;

Count squared(const Histogram& h) {
    Count v=0;
    for(const auto& [x,c]:h) v+=c*c;
    return v;
}
Histogram convolution(const Histogram& h, const Histogram& g) {
    Histogram out;
    for(const auto& [x,a]:h) for(const auto& [y,b]:g) out[addkey(x,y)]+=a*b;
    return out;
}
Count terminalWays(int k,int size) {
    long long fact[9]={1};
    for(int i=1;i<=k;++i) fact[i]=fact[i-1]*i;
    using Bag=std::vector<int>;
    std::vector<std::pair<Bag,Count>> bags;
    Bag a(size,0);
    std::function<void(int,int)> gen=[&](int j,int left) {
        if(j==size) {
            if(left) return;
            Count m=fact[k];
            for(int v:a) m/=fact[v];
            bags.emplace_back(a,m);
            return;
        }
        for(int v=0;v<=left;++v) {a[j]=v;gen(j+1,left-v);}
    };
    gen(0,k);
    Count total=0;
    for(const auto& [p,u]:bags) for(const auto& [q,v]:bags) {
        bool legal=true;
        for(int j=0;j<size;++j)
            if((p[j]+q[j]==0)||(p[j]-q[j])%3!=0) {legal=false;break;}
        if(legal) total+=u*v;
    }
    return total;
}
void run(const std::string& name,int n,const std::vector<std::string>& table) {
    const int width=table.size();
    const std::string zero(width,'0');
    auto flag=[&](int i,int j){return (table[i][j]-'0')%2==0;};
    for(int i=0;i<width;++i) for(int j=0;j<width;++j)
        assert(i==j ? table[i][j]=='0' : std::string("134").find(table[i][j])!=std::string::npos);
    std::vector<std::string> rows(n,zero);
    for(int i=0;i<n;++i) for(int j=0;j<width;++j)
        rows[i][j]=((table[i][j]-'0')%3==0 ? '1':'0');
    if(name=="allFive") {
        for(int i=0;i<5;++i) assert(flag(i,5+i) && flag(5+i,i));
        for(int j=0;j<width;++j) {
            int left=0,right=0;
            for(int i=0;i<5;++i) {left+=rows[i][j]-'0';right+=rows[i+5][j]-'0';}
            assert((left-right)%3==0);
            if(j<10) assert(j<5 ? (left==1 && right==4) : (left==4 && right==1));
        }
        auto b=rows;
        int rank=0;
        for(int j=0;j<width;++j) {
            int pivot=rank;
            while(pivot<n && b[pivot][j]=='0') ++pivot;
            if(pivot==n) continue;
            swap(b[pivot],b[rank]);
            for(int i=rank+1;i<n;++i) if(b[i][j]=='1')
                for(int h=j;h<width;++h) if(b[rank][h]=='1') b[i][h]=(b[i][h]=='1'?'0':'1');
            ++rank;
        }
        assert(rank==n);
    }
    auto q=pairCounts(table,n);
    for(int k:{4,5}) {
        std::array<int,5> labels{};
        std::map<std::string,long long> bins;
        visit(table,n,k,0,0,zero,labels,bins);
        Count e=0;
        for(auto& [_,w]:bins) e+=w*w;
        std::cout<<name<<" moment "<<k<<' '<<e<<' '<<q[k]<<'\n';
    }
    std::vector<unsigned> adj(n);
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(flag(i,j)&&flag(j,i)) adj[i]|=1U<<j;
    std::vector<int> orders={4};
    if(name=="orderEight") orders.push_back(8);
    for(int k:orders) {
        for(int m=1;m<2*k;m*=2) {
            Histogram bins;
            std::function<void(int,unsigned,const std::string&)> words;
            words=[&](int pos,unsigned avail,const std::string& sum) {
                if(pos==m) {++bins[sum];return;}
                for(unsigned s=avail;s;s&=s-1) {
                    int i=std::countr_zero(s);
                    words(pos+1,avail&adj[i],addkey(sum,rows[i],std::popcount(unsigned(pos))%2));
                }
            };
            words(0,(1U<<n)-1,zero);
            Histogram half={{zero,1}};
            for(int j=0;j<k/m;++j) half=convolution(half,bins);
            std::cout<<name<<" cliques "<<k<<' '<<m<<' '<<squared(half)<<'\n';
        }
        std::vector<Count> counts(k+1);
        std::function<void(int,unsigned,int)> subsets=[&](int start,unsigned avail,int size) {
            if(size) ++counts[size];
            if(size==k) return;
            for(int i=start;i<n;++i) if(avail&(1U<<i)) subsets(i+1,avail&adj[i],size+1);
        };
        subsets(0,(1U<<n)-1,0);
        Count last=0;
        for(int i=1;i<=k;++i) if(counts[i]) last+=counts[i]*terminalWays(k,i);
        std::cout<<name<<" cliques "<<k<<' '<<2*k<<' '<<last<<'\n';
    }
}
int main() {
    std::string name;
    int n,w;
    while(std::cin>>name>>n>>w) {
        if(n>=31) return 1;
        std::vector<std::string> t(w);
        for(auto& r:t) std::cin>>r;
        run(name,n,t);
    }
}
