// c++ -std=c++17 -O3 cross.cpp -o cross && ./cross
// Scan every 7-subset of the 71 nonzero elements. The eighth deletion is 0.
// No orbit reduction or branching on unmet progressions.
#include <array>
#include <iostream>
#include <stdexcept>
using namespace std;
using Mask=unsigned __int128;
Mask hit[72];
array<int,7> missing;
int sums[256], candidates=0, winners=0;
bool cube(Mask bad,int k,int lo){
    if(k==8) return true;
    int size=1<<k;
    for(int x=lo;x<72;x++){
        int j=0;
        for(;j<size;j++){
            int v=(sums[j]+x)%72;
            if((bad>>v)&1) break;
            sums[size+j]=v;
        }
        if(j==size && cube(bad,k+1,x))return true;
    }
    return false;
}
void scan(int k,int lo,Mask covered){
    if(k==7){
        if(covered!=((Mask(1)<<72)-1))return;
        candidates++;
        Mask bad=1;
        for(int x:missing)bad|=(Mask(1)<<x);
        if(!cube(bad,0,0)){
            winners++;
            cout<<"0";for(int x:missing)cout<<" "<<x;cout<<endl;
        }
        return;
    }
    for(int x=lo;x<=72-(7-k);x++){
        missing[k]=x;
        scan(k+1,x+1,covered|hit[x]);
    }
}
int main(){
    for(int x=0;x<72;x++)for(int j=1;j<=7;j++)hit[x*j%72]|=Mask(1)<<x;
    scan(0,1,hit[0]);
    cout<<candidates<<" diagonal complements, "<<winners<<" extremizers"<<endl;
    if(candidates!=21||winners!=3)throw runtime_error("unexpected counts");
}
