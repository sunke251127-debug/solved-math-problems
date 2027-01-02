#include "two_saddle_model.hpp"
using namespace iso;
int main(int argc,char**argv){
  if(argc!=2)return 2;
  FILE*out=std::fopen(argv[1],"wb");
  if(!out)return 3;
  produce(out);
  return std::fclose(out)!=0;
}
