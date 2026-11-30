#define main core_driver
#include "small.cpp"
#undef main
int main(){U a,m;while(std::cin>>a>>m) std::cout<<inv(a,m)<<'\n';}
