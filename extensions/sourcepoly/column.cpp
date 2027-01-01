#include <gmp.h>
#include <iostream>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <bit>
using namespace std;
static void check(bool ok,const char* message) {
   if(!ok)throw runtime_error(message);
}
using Z=mpz_t;
using fn=void(*)(mpz_ptr,mpz_srcptr,mpz_srcptr);
// Apply D_n(0) or its slope by a signed flip at each site. The last
// Majorana is diagonal and the first site has a fixed left pin.
static void act(Z* v,Z* w,int n,bool slope){
   const int d=1<<n;
   for(int i=0;i<d;i++){
      bool odd=popcount(unsigned(i))&1;
      if(slope){
         if(odd)mpz_neg(w[i],v[i]);else mpz_set(w[i],v[i]);
      }else mpz_set_ui(w[i],0);
   }
   for(int t=0;t<=n;t++){
      int h=1<<t;
      if(slope && h==d)break;
      if(!slope && t==0)continue;
      for(int i=0;i<d;i+=h){
         for(int j=i+(slope?0:h/2);j<i+h;j++){
            fn op=popcount(unsigned(j%h))%2?mpz_sub:mpz_add;
            op(w[j],w[j],v[j^(h%d)]);
         }
      }
   }
   if(!slope)for(int j=0;j<d;j++){
      mpz_mul_2exp(w[j],w[j],1);
      (popcount(unsigned(j))%2?mpz_add:mpz_sub)(w[j],w[j],v[j]);
   }
}
int main(int argc,char**argv) try {
   check(argc==2,"pass one bit count");
   size_t end;
   int n=stoi(argv[1],&end);
   check(end==string(argv[1]).size() && n>=1 && n<=14,"expected 1 to 14 free bits");
   int d=1<<n;
   Z *p=new Z[d+1], *v=new Z[d], *w=new Z[d];
   for(int i=0;i<=d;i++){
       mpz_init(p[i]);
       check(gmp_scanf("%Zd",p[i])==1,"truncated coefficient input");
       if(i<d){mpz_init(v[i]);mpz_init(w[i]);}
   }
   Z total;mpz_init(total);
   char extra;
   check(scanf(" %c",&extra)==EOF && !ferror(stdin),"trailing input or read error");
   mpz_ui_pow_ui(total,n+1,d/2);
   check(mpz_cmp(total,p[d])==0,"unexpected normalization");
   // D(t) v(t) = p(t) e_0.  The slope squares to (n+1) I.
   // At the beginning of step k, v holds the coefficient v_k.
   for(int k=d;k>=1;k--){
       act(v,w,n,false);
       mpz_sub(w[0],w[0],p[k]);
       act(w,v,n,true);
       mpz_set_ui(total,0);
       for(int j=0;j<d;j++){
           mpz_neg(v[j],v[j]);
           check(mpz_divisible_ui_p(v[j],n+1),"inexact division");
           mpz_divexact_ui(v[j],v[j],n+1);
           mpz_add(total,total,v[j]);
       }
       check(gmp_printf("%d %Zd %Zd\n",k-1,v[0],total)>0,"print failure");
   }
   act(v,w,n,false);
   check(mpz_cmp(w[0],p[0])==0,"constant term");
   for(int j=1;j<d;j++)check(!mpz_sgn(w[j]),"constant residual");
   check(!fflush(stdout),"flush failure");
   mpz_clear(total);
   for(int i=0;i<d;++i){mpz_clear(v[i]);mpz_clear(w[i]);mpz_clear(p[i]);}
   mpz_clear(p[d]);delete[]v;delete[]w;delete[]p;
} catch(const exception& e) {
   cerr<<"Rejected: "<<e.what()<<"\n";
   return 1;
}
