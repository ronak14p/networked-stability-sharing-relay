import StabilitySharing.Pair
import StabilitySharing.Core
noncomputable section
namespace Sharing

theorem negativeTrace {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) (stable : ∀ z ∈ M.charpoly.roots, z.re < 0) :
    M.trace.re < 0 := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have ne : M.charpoly.roots ≠ 0 := by
    intro h
    have e := (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots
    rw [M.charpoly_natDegree_eq_dim, h, Multiset.card_zero] at e
    exact (Fintype.card_pos.ne' e)
  generalize M.charpoly.roots = l at *
  induction l using Multiset.induction_on with
  | empty => contradiction
  | cons z l ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have hz := stable z (by simp)
    by_cases h : l = 0
    · simpa [h] using hz
    exact add_neg hz (ih (fun t ht => stable t (Multiset.mem_cons_of_mem ht)) h)

variable (m a k : ℝ)
def root (x y : ℝ) : Prop := (x+m)*(x-a)-y^2+k^2 = 0 ∧ (2*x+m-a)*y = 0

theorem abscissa :
    (∃ y, root m a k (alpha m a k) y) ∧ ∀ x y, root m a k x y → x ≤ alpha m a k := by
  let d := ((m+a)/2)^2-k^2
  change (∃ y, root m a k ((a-m)/2+√d) y) ∧
    ∀ x y, root m a k x y → x ≤ (a-m)/2+√d
  constructor
  · rcases le_total 0 d with h|h
    · refine ⟨0,?_,by ring⟩
      have e := Real.sq_sqrt h
      unfold d at *
      nlinarith
    · rw [Real.sqrt_eq_zero_of_nonpos h]
      refine ⟨√(-d),?_,by ring⟩
      have e := Real.sq_sqrt (neg_nonneg.mpr h)
      unfold d at *
      nlinarith
  · rintro x y ⟨p,q⟩
    rcases mul_eq_zero.mp q with h|h
    · linarith [Real.sqrt_nonneg d]
    · subst y
      have hd : 0 ≤ d := by unfold d; nlinarith [sq_nonneg (x-(a-m)/2)]
      have e := Real.sq_sqrt hd
      have u := Real.sqrt_nonneg d
      unfold d at *
      nlinarith

theorem pairHurwitz (h : a < m) :
    (∀ x y, root m a k x y → x < 0) ↔ m*a < k^2 := by
  rw [← threshold _ _ _ h]
  obtain ⟨⟨y,hy⟩,hu⟩ := abscissa m a k
  exact ⟨fun H => H _ _ hy, fun H x z hz => (hu x z hz).trans_lt H⟩
end Sharing
