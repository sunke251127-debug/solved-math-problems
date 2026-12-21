#include "two_saddle_model.hpp"
using namespace iso;
struct Chart{
    Table data;
    Shape base;
    Matrix t,q,e;
    Chart(FILE*in,Shape s):data(load(in,s)),base(s),
        t(grid[1],s[1]),q(grid[2],s[2]),e(grid[3],s[3]){}
    Table panel(int l){
        Shape d=base;
        Table u=transform(data,d,0,Matrix(1,d[0],false,l,grid[0]));d[0]=1;
        u=transform(u,d,2,q);d[2]=q.m;
        return transform(u,d,1,t);
    }
    void last(const Table&v,int row,V*z)const{
        int n=e.n;
        const V* d=v.data()+n*row;
        for(int i=0;i<grid[3];i++){
            V x{};
            for(int l=0;l<n;l++)addv(x,d[l],e.a[i*n+l]);
            z[i]=x;
        }
    }
};
int main(int argc,char**argv){
  if(argc!=4)return 2;
  static_assert(std::numeric_limits<F>::is_iec559&&std::numeric_limits<F>::digits==64);
  if(std::fegetround()!=FE_TONEAREST)return 2;
  FILE* in=std::fopen(argv[1],"rb");
  if(!in)return 3;
  Chart g(in,raw),auxI(in,aux);
  if(std::fgetc(in)!=EOF)return 4;
  std::fclose(in);
  std::cout<<std::setprecision(8);
  int first=atoi(argv[2]),last=atoi(argv[3]);
  if(first<0||last>grid[0]||first>=last)return 5;
  std::vector<F> e;
  for(int i=0;i<grid[3];i++)e.push_back(.875L+.075L*node(i,grid[3]));
  for(int i=first;i<last;i++){
      auto pg=g.panel(i),pi=auxI.panel(i);
      F H=.15L*(1+node(i,grid[0]));
      F sg=0,si=0,lo=10,hi=0,sm=0;
      int aj=0,ak=0,al=0,ar=0;
      for(int j=0;j<grid[1];j++){
          F t=13.625L+2.625L*node(j,grid[1]);
          for(int k=0;k<grid[2];k++){
              Vec a[grid[3]];V v[grid[3]],b[grid[3]];
              F q=.107L*node(k,2*grid[2]);
              sample(H,t,q,e,a);
              int row=j*grid[2]+k;
              g.last(pg,row,v);auxI.last(pi,row,b);
              for(int l=0;l<grid[3];l++)for(int m=0;m<4;m++){
                  F I=a[l][3*m],C=a[l][3*m+1],S=a[l][3*m+2];
                  F err=I*I*v[l][m]-(m?1+q*q:1)*(2*I*C-q*q*C*C+S*S);
                  if(!(I>0&&I<1&&abs(C)<1&&abs(S)<1&&abs(err)<.1L&&abs(b[l][m])<1))return 6;
                  if(abs(err)>sg)sg=abs(err),aj=j,ak=k,al=l,ar=m;
                  si=max(si,abs(I-b[l][m]));
                  lo=min(lo,I);hi=max(hi,I);
                  sm=max(sm,abs(v[l][m]));
              }
          }
      }
      std::cout<<"Panel "<<i<<" G "<<sg<<" I "<<si<<" span "<<lo<<" "<<hi<<" max "<<sm<<" where "<<aj<<" "<<ak<<" "<<al<<" "<<ar<<std::endl;
  }
}
