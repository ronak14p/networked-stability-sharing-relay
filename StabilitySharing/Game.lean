import StabilitySharing.Pair
namespace Sharing

theorem gauge (p u v c : ℝ) :
    p*(1-p)*((u+c)-(v+c)) = p*(1-p)*(u-v) ∧
    p*(u+c)+(1-p)*(v+c) = p*u+(1-p)*v+c := by
  constructor <;> ring

theorem game (x f : ℝ) :
    (1+x)/2*f+(1-x)/2*(-f) = x*f ∧
    2*((1+x)/2)*((1-x)/2)*(f-(-f)) = (1-x^2)*f := by
  constructor <;> ring

theorem welfare (k x y : ℝ) : x*(k*y)+y*(-k*x) = 0 := by ring

theorem nonlinear (x y : ℝ) (h : 0 < x^2+y^2) (u : x^2+y^2 ≤ 1/36) :
    0 < pairV 3 1 2 x y ∧
    pairD 3 1 2 x y ((1-x^2)*(-3*x+2*y)) ((1-y^2)*(-2*x+y)) ≤ -2*(x^2+y^2) := by
  refine ⟨pairPositive _ _ _ (by norm_num) x y h, ?_⟩
  unfold pairD
  nlinarith [sq_nonneg (x^2+x*y), sq_nonneg (y^2-x*y), sq_nonneg (x*y),
    sq_nonneg (y^2), mul_nonneg h.le (sub_nonneg.mpr u)]
end Sharing
