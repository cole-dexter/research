#include <cstdio>
#include <cstdlib>
int main(int argc,char**argv){
  volatile double g1lo=atof(argv[1]), g1hi=atof(argv[2]); int nb=8;
  double a0=g1lo,a1=g1hi; int i=nb-1;
  double hi=a0+(a1-a0)*(i+1)/nb;
  printf("a1=%.17g last hi=%.17g  PI_LO=%.17g diff(hi-a1)=%g\n",a1,hi,3.141592653589793,hi-a1);
  // contiguity
  int bad=0; for(int k=0;k<nb;k++){ volatile double h=a0+(a1-a0)*(k+1)/nb; volatile double l=a0+(a1-a0)*(k+1)/nb; if(h!=l)bad++; }
  printf("bad %d\n",bad);
  double b0=1.5707963267948966-1e-9,b1=3.1415926535897936; printf("g2 last hi=%.17g\n", b0+(b1-b0)*8/8);
  double c1=6.2831853071795872; printf("beta hi=%.17g  (2pi=6.283185307179586476...)\n", 0.0+(c1-0.0)*32/32);
}
