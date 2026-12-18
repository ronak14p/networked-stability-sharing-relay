import StabilitySharing.Capacity
namespace Sharing

def stable3 (u v w : ℝ) := ∀ x y : ℝ,
    x^3-3*x*y^2+u*(x^2-y^2)+v*x+w = 0 →
    (3*x^2-y^2+2*u*x+v)*y = 0 → x < 0

theorem factorTest (r p q : ℝ) (h : stable3 (r+p) (q+r*p) (r*q)) :
    0 < r ∧ 0 < p ∧ 0 < q := by
  have hr := h (-r) 0 (by ring) (by ring)
  have quad : ∀ x y : ℝ, x^2-y^2+p*x+q = 0 → (2*x+p)*y = 0 → x < 0 := by
    intro x y a b
    apply h x y
    · linear_combination (x+r)*a - y*b
    · linear_combination y*a + (x+r)*b
  rcases le_total 0 ((p/2)^2-q) with d|d
  · have e := Real.sq_sqrt d
    have hx := quad (-p/2 + √((p/2)^2-q)) 0 (by nlinarith) (by ring)
    have hp := Real.sqrt_nonneg ((p/2)^2-q)
    exact ⟨by linarith,by linarith,by nlinarith⟩
  · have e := Real.sq_sqrt (show 0 ≤ q-(p/2)^2 by linarith)
    have hx := quad (-p/2) (√(q-(p/2)^2)) (by nlinarith) (by ring)
    exact ⟨by linarith,by linarith,by nlinarith⟩

theorem cubicCriterion (u v w : ℝ) :
    stable3 u v w ↔ 0 < u ∧ 0 < v ∧ 0 < w ∧ w < u*v := by
  refine ⟨?_, fun ⟨hu,hv,hw,hg⟩ => cubicStable u v w hu hv hw hg⟩
  intro h
  let R := 1+|u|+|v|+|w|
  have hR : 1 ≤ R := by unfold R; linarith [abs_nonneg u,abs_nonneg v,abs_nonneg w]
  have h2 : 1 ≤ R^2 := by nlinarith
  have bound : |u*R^2| + |v*R| + |w| ≤ R^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ R^2),
      abs_of_nonneg (by linarith : 0 ≤ R)]
    have eq : R^3 = (1+|u|+|v|+|w|)*R^2 := by unfold R; ring
    rw [eq]
    nlinarith [mul_nonneg (abs_nonneg v) (show 0 ≤ R^2-R by nlinarith),
      mul_nonneg (abs_nonneg w) (show 0 ≤ R^2-1 by linarith)]
  let f := fun t : ℝ => t^3+u*t^2+v*t+w
  have low : f (-R) ≤ 0 := by
    unfold f
    linarith [le_abs_self (u*R^2),neg_le_abs (v*R),le_abs_self w]
  have high : 0 ≤ f R := by
    unfold f
    linarith [neg_le_abs (u*R^2),neg_le_abs (v*R),neg_le_abs w]
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (by linarith : -R ≤ R) cf.continuousOn
    (show 0 ∈ Set.Icc (f (-R)) (f R) from ⟨low,high⟩)
  unfold f at hz
  let r := -z
  let p := u-r
  let q := v-r*p
  have a : u = r+p := by unfold p; ring
  have b : v = q+r*p := by unfold q; ring
  have c : w = r*q := by unfold q p r; linarith
  rw [a,b,c] at h ⊢
  obtain ⟨hr,hp,hq⟩ := factorTest _ _ _ h
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  nlinarith [mul_pos hp hq,mul_pos (sq_pos_of_pos hr) hp,mul_pos hr (sq_pos_of_pos hp)]

theorem witness :
    RH 5 1 1 9 1 ∧ ¬ RH 5 1 1 8 1 ∧ ¬ RH 5 1 1 9 0 := by
  norm_num [RH,c1,c0]
end Sharing
