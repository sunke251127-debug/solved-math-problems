// Repeat the short-saddle contours around t=12.011 for 73 <= lambda <= 80.
#define SINGLE_SADDLE
#include "effective_circle.cpp"
#undef SINGLE_SADDLE
int main(){
    static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    for(int mode=0;mode<2;mode++){
        for(int i=0;i<32;i++){
            double a=mode?.25:0,h=mode?1./128.:13./128.;
            circ::panel({lo(12.01),hi(12.012)},{73,80},{a+h*i,a+h*(i+1)},mode);
        }
        std::cout<<"PASS contour "<<mode<<" cells "<<circ::count[mode]<<std::endl;
    }
    return 0;
}
