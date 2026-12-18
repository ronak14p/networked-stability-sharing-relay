import StabilitySharing.Rank
namespace Sharing
noncomputable section
open Finset Module
variable {ι δ : Type} [Fintype ι] [Fintype δ]

def weighted (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, a i * x i * y i)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

theorem weightedSym (a x y : ι → ℝ) : weighted a x y = weighted a y x := by
  simp only [weighted,LinearMap.mk₂_apply]
  apply sum_congr rfl
  intros
  ring

def links (k : δ → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (δ → ℝ) where
  toFun x j := ∑ i, k j i * x i
  map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    ext
    simp [mul_sum]
    apply sum_congr rfl
    intros
    ring

theorem network (k : δ → ι → ℝ) (m : δ → ℝ) (a : ι → ℝ)
    (hm : ∀ j, 0 < m j) (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (ha : ∀ i, l ≤ a i ∧ a i ≤ u)
    (rk : finrank ℝ (LinearMap.range (links k)) < Fintype.card ι) :
    ∃ t ∈ Set.Icc l u, 0 < t ∧ ∃ (x : δ → ℝ) (v : ι → ℝ), ‖v‖ = 1 ∧
      (∀ j, -m j*x j + ∑ i, k j i*v i = t*x j) ∧
      ∀ i, a i*v i - ∑ j, k j i*x j = t*v i := by
  classical
  have h := (links k).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  have hn : LinearMap.ker (links k) ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨z,hz,nz⟩ := (LinearMap.ker (links k)).ne_bot_iff.mp hn
  let T := fun t : ℝ => weighted (fun j => (m j + max t l)⁻¹)
  have ct : Continuous (fun p : ℝ × (δ → ℝ) => T p.1 p.2 p.2) := by
    simp only [T,weighted,LinearMap.mk₂_apply]
    apply continuous_finsetSum
    intro j _
    have hn' : ∀ p : ℝ × (δ → ℝ), m j + max p.1 l ≠ 0 :=
      fun p => ne_of_gt (add_pos (hm j) (hl.trans_le (le_max_right _ _)))
    fun_prop (disch := exact hn')
  have pos : ∀ w, 0 ≤ T u w w := by
    intro w
    simp only [T,weighted,LinearMap.mk₂_apply]
    apply sum_nonneg
    intro j _
    rw [mul_assoc,← sq]
    have := hm j
    positivity
  have bounds : ∀ v : ι → ℝ, l * weighted (fun _ => 1) v v ≤ weighted a v v ∧
      weighted a v v ≤ u * weighted (fun _ => 1) v v := by
    intro v
    simp only [weighted,LinearMap.mk₂_apply,one_mul,mul_sum]
    constructor <;> apply sum_le_sum <;> intro i _
    · rw [mul_assoc (a i)]
      exact mul_le_mul_of_nonneg_right (ha i).1 (mul_self_nonneg _)
    · rw [mul_assoc (a i)]
      exact mul_le_mul_of_nonneg_right (ha i).2 (mul_self_nonneg _)
  obtain ⟨t,ht,pt,v,hv,eq⟩ := deficient (links k) ⟨z,nz,hz⟩ (weighted a)
    (weighted (fun _ => 1)) T (weightedSym _) (weightedSym _) (fun _ => weightedSym _)
    (by simp only [weighted,LinearMap.mk₂_apply]; fun_prop)
    (by simp only [weighted,LinearMap.mk₂_apply]; fun_prop)
    ct hl hlu (fun v => (bounds v).1) (fun v => (bounds v).2) pos
  refine ⟨t,ht,pt,fun j => (m j+t)⁻¹ * (links k v j),v,hv,?_,?_⟩
  · intro j
    change -m j*((m j+t)⁻¹ * (links k v j)) + links k v j = _
    have := hm j
    field_simp
    ring
  · intro i
    have e := eq (fun r => if i = r then 1 else 0)
    simp [weighted,T,links,max_eq_left ht.1] at e
    simp only [links,LinearMap.coe_mk,AddHom.coe_mk]
    rw [sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add]
    simpa [mul_comm,mul_left_comm,mul_assoc] using e

theorem starNetwork (k a : ι → ℝ) (m : ℝ) (hm : 0 < m)
    (n : 1 < Fintype.card ι) (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (ha : ∀ i, l ≤ a i ∧ a i ≤ u) :
    ∃ t ∈ Set.Icc l u, 0 < t ∧ ∃ (x : ℝ) (v : ι → ℝ), ‖v‖ = 1 ∧
      -m*x + ∑ i, k i*v i = t*x ∧ ∀ i, a i*v i - k i*x = t*v i := by
  have rk : finrank ℝ (LinearMap.range (links (fun _ : Unit => k))) < Fintype.card ι := by
    apply lt_of_le_of_lt (Submodule.finrank_le _)
    simpa using n
  obtain ⟨t,ht,pt,x,v,hv,e,f⟩ := network (fun _ : Unit => k) (fun _ => m) a
    (fun _ => hm) l u hl hlu ha rk
  exact ⟨t,ht,pt,x (),v,hv,e (),fun i => by simpa using f i⟩
end
end Sharing
