import Mathlib
noncomputable section
namespace Sharing
variable (m a b x y : ℝ)

theorem star (ha : 0 < a) (hb : 0 < b) (tr : a+b < m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (c : 0 < x+y+a*b-m*(a+b)) : m*a*b-b*x-a*y < 0 := by
  rcases le_total a b with h | h
  · nlinarith [mul_pos ha c, mul_nonneg (sub_nonneg.mpr h) hx,
      mul_pos (sq_pos_of_pos ha) (show 0 < m-b by linarith)]
  · nlinarith [mul_pos hb c, mul_nonneg (sub_nonneg.mpr h) hy,
      mul_pos (sq_pos_of_pos hb) (show 0 < m-a by linarith)]

def c1 := x+y+a*b-m*(a+b)
def c0 := m*a*b+m*y-b*x
def RH := a+b < m ∧ 0 < c1 m a b x y ∧ 0 < c0 m a b x y ∧
  c0 m a b x y < (m-a-b)*c1 m a b x y
def floorX := m^2*(a+b)/(m+b)
def floorY := b^2*(m-a)/(m+b)

theorem floors (ha : 0 < a) (hb : 0 < b) (h : RH m a b x y) :
    floorX m a b < x ∧ floorY m a b < y := by
  rcases h with ⟨ht,hp,hq,hr⟩
  have d : 0 < m+b := by linarith
  unfold floorX floorY
  rw [div_lt_iff₀ d, div_lt_iff₀ d]
  unfold c1 c0 at *
  constructor
  · nlinarith [mul_pos (add_pos ha hb) hp]
  · nlinarith [mul_pos hb hp]

theorem approach (ha : 0 < a) (hb : 0 < b) (ht : a+b < m) (e : ℝ) (he : 0 < e) :
    RH m a b (floorX m a b + (m-(m-a-b)/2)*e/(m+b))
      (floorY m a b + (b+(m-a-b)/2)*e/(m+b)) := by
  have d : 0 < m+b := by linarith
  have p : c1 m a b (floorX m a b + (m-(m-a-b)/2)*e/(m+b))
      (floorY m a b + (b+(m-a-b)/2)*e/(m+b)) = e := by
    unfold c1 floorX floorY
    field_simp
    ring
  have r : c0 m a b (floorX m a b + (m-(m-a-b)/2)*e/(m+b))
      (floorY m a b + (b+(m-a-b)/2)*e/(m+b)) = (m-a-b)/2*e := by
    unfold c0 floorX floorY
    field_simp
    ring
  unfold RH
  rw [p,r]
  have u : 0 < m-a-b := by linarith
  exact ⟨ht,he,by positivity,by nlinarith [mul_pos u he]⟩

theorem capacity (ha : 0 < a) (hb : 0 < b) :
    (∃ k w : ℝ, k^2 ≤ x ∧ w^2 ≤ y ∧ RH m a b (k^2) (w^2)) ↔
    a+b < m ∧ floorX m a b < x ∧ floorY m a b < y := by
  constructor
  · rintro ⟨k,w,hk,hw,h⟩
    obtain ⟨u,v⟩ := floors _ _ _ _ _ ha hb h
    exact ⟨h.1,u.trans_le hk,v.trans_le hw⟩
  rintro ⟨ht,hx,hy⟩
  let e := min (x-floorX m a b) (y-floorY m a b)
  have he : 0 < e := lt_min (sub_pos.mpr hx) (sub_pos.mpr hy)
  have hm : 0 < m := by linarith
  have ht' : 0 < m-a-b := by linarith
  have hu : 0 < m-(m-a-b)/2 := by linarith
  have hv : 0 < b+(m-a-b)/2 := by linarith
  let u := (m-(m-a-b)/2)*e/(m+b)
  let v := (b+(m-a-b)/2)*e/(m+b)
  have pu : 0 < u := by unfold u; positivity
  have pv : 0 < v := by unfold v; positivity
  have eq : u+v = e := by unfold u v; field_simp; ring
  have fx : 0 < floorX m a b := by unfold floorX; positivity
  have fy : 0 < floorY m a b := by
    have : 0 < m-a := by linarith
    unfold floorY
    positivity
  refine ⟨√(floorX m a b+u),√(floorY m a b+v),?_⟩
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have ex : e ≤ x-floorX m a b := min_le_left _ _
  have ey : e ≤ y-floorY m a b := min_le_right _ _
  exact ⟨by linarith,by linarith,approach _ _ _ ha hb ht e he⟩

theorem rateCapacity (ha : 0 < a) (hb : 0 < b) (r : ℝ) (hr : 0 ≤ r) :
    (∃ k w : ℝ, k^2 ≤ x ∧ w^2 ≤ y ∧ RH (m-r) (a+r) (b+r) (k^2) (w^2)) ↔
    3*r < m-a-b ∧ (m-r)^2*(a+b+2*r)/(m+b) < x ∧
      (b+r)^2*(m-a-2*r)/(m+b) < y := by
  rw [capacity _ _ _ _ _ (by linarith) (by linarith)]
  unfold floorX floorY
  rw [show m-r+(b+r) = m+b by ring, show a+r+(b+r) = a+b+2*r by ring,
    show m-r-(a+r) = m-a-2*r by ring]
  exact and_congr_left' (by constructor <;> intro <;> linarith)
end Sharing

namespace Sharing

theorem starRoot (m a b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t ∈ Set.uIcc a b, (t+m)*(t-a)*(t-b)+x*(t-b)+y*(t-a) = 0 := by
  let p := fun t => (t+m)*(t-a)*(t-b)+x*(t-b)+y*(t-a)
  have c : Continuous p := by unfold p; fun_prop
  have ea : p a = x*(a-b) := by unfold p; ring
  have eb : p b = y*(b-a) := by unfold p; ring
  rcases le_total a b with h|h
  · rw [Set.uIcc_of_le h]
    exact intermediate_value_Icc h c.continuousOn
      (show 0 ∈ Set.Icc (p a) (p b) by rw [ea,eb]; constructor <;> nlinarith)
  · rw [Set.uIcc_of_ge h]
    exact intermediate_value_Icc h c.continuousOn
      (show 0 ∈ Set.Icc (p b) (p a) by rw [ea,eb]; constructor <;> nlinarith)

theorem cubicStable (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (gap : w < u*v) (x y : ℝ)
    (r : x^3-3*x*y^2+u*(x^2-y^2)+v*x+w = 0)
    (i : (3*x^2-y^2+2*u*x+v)*y = 0) : x < 0 := by
  by_contra! h
  rcases mul_eq_zero.mp i with e|e
  · have eq : 8*x^3 + 8*u*x^2 + 2*u^2*x + 2*v*x + (u*v-w) = 0 := by
      linear_combination (3*x+u)*e - r
    have : 0 < u*v-w := sub_pos.mpr gap
    exact (ne_of_gt (by positivity : 0 < 8*x^3 + 8*u*x^2 + 2*u^2*x + 2*v*x + (u*v-w))) eq
  · subst y
    have eq : x^3+u*x^2+v*x+w = 0 := by simpa using r
    exact (ne_of_gt (by positivity : 0 < x^3+u*x^2+v*x+w)) eq
end Sharing

namespace Sharing
noncomputable section
def wall (p d t : ℝ) := (p-t)^2*(p-d+2*t)

theorem wallGrowth (p d r t : ℝ) (h : r < t) (ht : 3*t ≤ d) (hp : t < p) :
    wall p d r < wall p d t := by
  have e : wall p d t - wall p d r =
      2*(p-t)*(d-3*t)*(t-r) + (3*(p-t)+(d-3*t))*(t-r)^2 + 2*(t-r)^3 := by
    unfold wall
    ring
  have h₁ := sub_pos.mpr h
  have h₂ := sub_nonneg.mpr ht
  have h₃ := sub_pos.mpr hp
  rw [← sub_pos, e]
  positivity

theorem secondGrowth (b d r t : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (h : r < t)
    (ht : 3*t ≤ d) :
    (b+r)^2*(b+d-2*r) < (b+t)^2*(b+d-2*t) := by
  have e : (b+t)^2*(b+d-2*t) - (b+r)^2*(b+d-2*r) =
      2*(b+r)*(d-3*t)*(t-r) + (3*(b+r)+(d-3*t))*(t-r)^2 + (t-r)^3 := by
    ring
  have h₁ := sub_pos.mpr h
  have h₂ := sub_nonneg.mpr ht
  rw [← sub_pos, e]
  positivity
end
end Sharing
