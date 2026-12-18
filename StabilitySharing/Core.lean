import Mathlib
noncomputable section
namespace Sharing
open Finset
variable {ι : Type} [Fintype ι]

theorem budget (Z : ι → ι → ℝ) (sk : ∀ i j, Z i j = -Z j i) (x : ι → ℝ) :
    ∑ i, x i * ∑ j, Z i j * x j = 0 := by
  simp_rw [mul_sum]
  have h : ∑ i, ∑ j, x i * (Z i j * x j) = -(∑ i, ∑ j, x i * (Z i j * x j)) := by
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sk j i]
    ring
  linarith

omit [Fintype ι] in
theorem componentTrace (S Z : ι → ι → ℝ) (sk : ∀ i j, Z i j = -Z j i) (C : Finset ι) :
    ∑ i ∈ C, (S i i + Z i i) = ∑ i ∈ C, S i i := by
  apply sum_congr rfl
  intro i _
  linarith [sk i i]

omit [Fintype ι] in
theorem pooling (S Z : ι → ι → ℝ) (sk : ∀ i j, Z i j = -Z j i) (C : Finset ι)
    {α : Type} [Fintype α] [Nonempty α] (roots : α → ℂ)
    (traceEq : ∑ i ∈ C, (S i i + Z i i) = ∑ j, (roots j).re)
    (stable : ∀ j, (roots j).re < 0) : 0 < ∑ i ∈ C, -S i i := by
  rw [sum_neg_distrib, ← componentTrace S Z sk, traceEq]
  exact neg_pos.mpr (sum_neg (fun i _ => stable i) univ_nonempty)

end Sharing

namespace Sharing
theorem cover {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, Zero (E i)]
    (V L : ∀ i, E i → ℝ) (zero : ∀ i, V i 0 = 0 ∧ L i 0 = 0)
    (strict : ∀ i x, x ≠ 0 → 0 < V i x ∧ L i x < 0)
    (x : ∀ i, E i) (hx : x ≠ 0) :
    0 < ∑ i, V i (x i) ∧ ∑ i, L i (x i) < 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  constructor
  · refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,(strict j _ hj).1⟩
    by_cases h : x i = 0
    · rw [h,(zero i).1]
    exact (strict i _ h).1.le
  · refine Finset.sum_neg' (fun i _ => ?_) ⟨j,Finset.mem_univ _,(strict j _ hj).2⟩
    by_cases h : x i = 0
    · rw [h,(zero i).2]
    exact (strict i _ h).2.le
end Sharing
