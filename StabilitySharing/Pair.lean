import Mathlib
noncomputable section
namespace Sharing
variable (m a k : ℝ)

def alpha : ℝ := (a-m)/2 + Real.sqrt (((m+a)/2)^2-k^2)

theorem threshold (h : a < m) : alpha m a k < 0 ↔ m*a < k^2 := by
  unfold alpha
  rw [show ∀ r : ℝ, (a-m)/2 + r < 0 ↔ r < (m-a)/2 from fun r => by constructor <;> intro <;> linarith, Real.sqrt_lt' (by linarith : 0 < (m-a)/2)]
  constructor <;> intro <;> nlinarith

theorem badRoot (h : k^2 ≤ m*a) :
    0 ≤ alpha m a k ∧ (alpha m a k + m)*(alpha m a k - a) + k^2 = 0 := by
  unfold alpha
  have hs := Real.sq_sqrt (show 0 ≤ ((m+a)/2)^2-k^2 by nlinarith [sq_nonneg (m-a)])
  constructor
  · nlinarith [Real.sqrt_nonneg (((m+a)/2)^2-k^2)]
  · nlinarith

theorem plateau (h : ((m+a)/2)^2 ≤ k^2) : alpha m a k = (a-m)/2 := by
  simp [alpha, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]

theorem improvement (j : ℝ) (h : j^2 < k^2) (u : k^2 ≤ ((m+a)/2)^2) :
    alpha m a k < alpha m a j := by
  unfold alpha
  exact add_lt_add_right (Real.sqrt_lt_sqrt (sub_nonneg.mpr u) (by linarith)) _

def pairV (x y : ℝ) := (k^2-m*a)*(x^2+y^2) + (a*x-k*y)^2 + (k*x-m*y)^2

theorem pairPositive (h : m*a < k^2) (x y : ℝ) (v : 0 < x^2+y^2) :
    0 < pairV m a k x y := by
  unfold pairV
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr h) v) (sq_nonneg _)) (sq_nonneg _)

def pairD (x y u v : ℝ) := 2*((k^2-m*a)*(x*u+y*v) +
  (a*x-k*y)*(a*u-k*v) + (k*x-m*y)*(k*u-m*v))

theorem pairIdentity (x y : ℝ) :
    pairD m a k x y (-m*x+k*y) (-k*x+a*y) =
      -2*(m-a)*(k^2-m*a)*(x^2+y^2) := by
  unfold pairD
  ring

theorem matched {ι : Type} [Fintype ι] [Nonempty ι] (μ l g : ι → ℝ)
    (h : ∀ i, l i < μ i) (s : ∀ i, alpha (μ i) (l i) (g i) < 0) :
    ∑ i, μ i*l i < ∑ i, (g i)^2 :=
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    (threshold _ _ _ (h i)).mp (s i)
end Sharing

namespace Sharing
theorem pairCertificate (m a k : ℝ) (h : a < m) (d : m*a < k^2)
    (x y : ℝ) (p : 0 < x^2+y^2) :
    0 < pairV m a k x y ∧ pairD m a k x y (-m*x+k*y) (-k*x+a*y) < 0 := by
  rw [pairIdentity]
  refine ⟨pairPositive _ _ _ d x y p, ?_⟩
  have hm := sub_pos.mpr h
  have hd := sub_pos.mpr d
  rw [neg_mul, neg_mul, neg_mul]
  exact neg_neg_of_pos (by positivity)
end Sharing
