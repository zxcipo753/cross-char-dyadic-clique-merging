// Histograms by unordered multiset, exact multinomial multiplicities.
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
void visit(const vector<string>& raw,int n,int target,int used,int lower,
           string sum,array<int,5>& labels,map<string,long long>& bins) {
    static constexpr int fact[]={1,1,2,6,24,120};
    if(used==target) {
        int multiplicity=fact[target];
        for(int start=0;start<target;) {
            int end=start+1;
            while(end<target && labels[end]==labels[start])++end;
            multiplicity/=fact[end-start];
            start=end;
        }
        bins[sum]+=multiplicity;
        return;
    }
    for(int i=lower;i<n;++i) {
        string s=sum;
        for(size_t j=0;j<s.size();++j) s[j]=char(((s[j]-'0')+(raw[i][j]-'0'))%3+'0');
        labels[used]=i;visit(raw,n,target,used+1,i,s,labels,bins);
    }
}
string addkey(const string& a,const string& b,bool subtract=false) {
    string s(a.size(),'0');
    for(size_t i=0;i<s.size();++i) {
        int d=(a[i]-'0')+(subtract?-1:1)*(b[i]-'0');
        s[i]=char('0'+(d+3)%3);
    }
    return s;
}
array<long long,6> pairCounts(const vector<string>& raw,int n) {
    string zero(raw.size(),'0');
    map<string,long long> edges,twice;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)if((raw[j][i]-'0')%2==0) {
        string x=raw[i],y=raw[j];
        for(char& c:x)c=char('0'+((c-'0')%3==0));
        for(char& c:y)c=char('0'+((c-'0')%3==0));
        ++edges[addkey(x,y,true)];
    }
    for(const auto& [x,a]:edges)for(const auto& [y,b]:edges)twice[addkey(x,y)]+=a*b;
    array<long long,6> result{};
    auto weight=[&](const string& z){auto it=twice.find(z);return it==twice.end()?0LL:it->second;};
    for(const auto& [x,c]:edges)result[3]+=c*weight(addkey(zero,x,true));
    for(const auto& [x,c]:twice){
        string neg=addkey(zero,x,true);
        result[4]+=c*weight(neg);
        for(const auto& [y,b]:edges)result[5]+=c*b*weight(addkey(neg,y,true));
    }
    return result;
}

#ifndef MOD6_ORDER_HELPERS_ONLY
int main() {
    set<string> selected={"exact3","tenDirections","sixSlotBase3","oneClass4","oneClass8","hereditaryDigit"};
    string name;int n,w;
    while(cin>>name>>n>>w) {
        vector<string> raw(w);
        for(auto& s:raw)cin>>s;
        if(!selected.contains(name))continue;
        const auto paired=pairCounts(raw,n);
        for(int k=3;k<=5;++k) {
            array<int,5> labels{};map<string,long long> bins;
            visit(raw,n,k,0,0,string(w,'0'),labels,bins);
            long long total=0,energy=0,expected=1;
            for(auto& [s,t]:bins){total+=t;energy+=t*t;}
            for(int j=0;j<k;++j)expected*=n;
            assert(total==expected);
            cout<<name<<' '<<k<<' '<<bins.size()<<' '<<energy<<' '<<paired[k]<<'\n';
        }
    }
}
#endif
