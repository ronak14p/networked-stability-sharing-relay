import Mathlib
noncomputable section
namespace Sharing
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem nullForm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (sym : ∀ x y, B x y = B y x)
    (neg : ∀ x, B x x ≤ 0) (v : E) (hv : B v v = 0) (y : E) : B v y = 0 := by
  have h : ∀ t : ℝ, 0 ≤ (0:ℝ)*(t*t)+(-2*B v y)*t+(-B y y) := by
    intro t
    have ht := neg (t • v+y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hv, sym y v] at ht
    nlinarith
  have d := discrim_le_zero h
  unfold discrim at d
  nlinarith [sq_nonneg (B v y)]

theorem schurCrossing (B : ℝ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (sym : ∀ t x y, B t x y = B t y x)
    (cont : Continuous (fun p : ℝ × E => B p.1 p.2 p.2))
    {a b : ℝ} (hab : a ≤ b)
    (low : ∃ v, ‖v‖ = 1 ∧ 0 ≤ B a v v)
    (high : ∀ v, B b v v ≤ 0) :
    ∃ t ∈ Icc a b, ∃ v, ‖v‖ = 1 ∧ ∀ y, B t v y = 0 := by
  let D := (Icc a b ×ˢ Metric.sphere (0:E) 1) ∩
    {p : ℝ × E | 0 ≤ B p.1 p.2 p.2}
  have hc : IsCompact D := (isCompact_Icc.prod (isCompact_sphere (0:E) 1)).inter_right
    (isClosed_le continuous_const cont)
  obtain ⟨z,hz,hza⟩ := low
  have ne : D.Nonempty := ⟨(a,z), ⟨⟨le_rfl,hab⟩, by simpa [Metric.mem_sphere] using hz⟩, hza⟩
  obtain ⟨⟨t,v⟩,⟨⟨⟨hat,htb⟩,hv⟩,hp⟩,hm⟩ := hc.exists_isMaxOn ne continuous_fst.continuousOn
  change 0 ≤ B t v v at hp
  change a ≤ t at hat
  change t ≤ b at htb
  have hu : ∀ y, ‖y‖ = 1 → B t y y ≤ 0 := by
    intro y hy
    by_contra! h
    have cy : Continuous (fun r => B r y y) :=
      cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨r,⟨htr,hrb⟩,he⟩ := intermediate_value_Icc' htb cy.continuousOn
      (show B t y y/2 ∈ Icc (B b y y) (B t y y) from ⟨by linarith [high y], by linarith⟩)
    change B r y y = B t y y/2 at he
    have hr : (r,y) ∈ D := ⟨⟨⟨hat.trans htr,hrb⟩, by simpa [Metric.mem_sphere] using hy⟩,
      show 0 ≤ B r y y by linarith⟩
    have e : r = t := le_antisymm (hm hr) htr
    subst r
    linarith
  have hn : ∀ y, B t y y ≤ 0 := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have h := hu (‖y‖⁻¹ • y) (by simp [norm_smul, hy])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    by_contra! h'
    exact (not_lt.mpr h) (by positivity)
  exact ⟨t,⟨hat,htb⟩,v,by simpa [Metric.mem_sphere] using hv,
    nullForm _ (sym t) hn v (le_antisymm (hn v) hp)⟩

theorem deficient {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →ₗ[ℝ] F) (ker : ∃ z, z ≠ 0 ∧ K z = 0)
    (D I : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : ℝ → F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (sd : ∀ x y, D x y = D y x) (si : ∀ x y, I x y = I y x)
    (st : ∀ t x y, T t x y = T t y x)
    (cd : Continuous (fun x => D x x)) (ci : Continuous (fun x => I x x))
    (ct : Continuous (fun p : ℝ × F => T p.1 p.2 p.2))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (lo : ∀ x, a * I x x ≤ D x x) (hi : ∀ x, D x x ≤ b * I x x)
    (pt : ∀ x, 0 ≤ T b x x) :
    ∃ t ∈ Icc a b, 0 < t ∧ ∃ v, ‖v‖ = 1 ∧ ∀ y,
      D v y - t * I v y = T t (K v) (K y) := by
  let B := fun t : ℝ => D - t • I - (T t).compl₁₂ K K
  have eq : ∀ t x y, B t x y = D x y - t * I x y - T t (K x) (K y) := by
    intros
    simp [B]
  have sy : ∀ t x y, B t x y = B t y x := by
    intro t x y
    rw [eq,eq,sd x y,si x y,st t (K x) (K y)]
  have cb : Continuous (fun p : ℝ × E => B p.1 p.2 p.2) := by
    simp_rw [eq]
    exact ((cd.comp continuous_snd).sub
      (continuous_fst.mul (ci.comp continuous_snd))).sub
      (ct.comp (continuous_fst.prodMk (K.continuous_of_finiteDimensional.comp continuous_snd)))
  obtain ⟨z,hz,hk⟩ := ker
  have low : ∃ v, ‖v‖ = 1 ∧ 0 ≤ B a v v := by
    refine ⟨‖z‖⁻¹ • z, by simp [norm_smul,hz], ?_⟩
    rw [eq]
    have hh : K (‖z‖⁻¹ • z) = 0 := by simp [hk]
    rw [hh, map_zero, sub_zero]
    exact sub_nonneg.mpr (lo _)
  have high : ∀ v, B b v v ≤ 0 := by
    intro v
    rw [eq]
    linarith [hi v,pt (K v)]
  obtain ⟨t,ht,v,hv,h⟩ := schurCrossing B sy cb hab low high
  exact ⟨t,ht,ha.trans_le ht.1,v,hv,fun y => sub_eq_zero.mp ((eq t v y).symm.trans (h y))⟩
end Sharing

namespace Sharing
theorem branchCount {ι : Type} (a b : ι → ℝ) (f : ι → ℝ → ℝ)
    (bounds : ∀ i, 0 < a i ∧ a i ≤ b i)
    (cont : ∀ i, ContinuousOn (f i) (Set.Icc (a i) (b i)))
    (sandwich : ∀ i t, t ∈ Set.Icc (a i) (b i) →
      a i - t ≤ f i t ∧ f i t ≤ b i - t) :
    ∃ roots : ι → ℝ, ∀ i, roots i ∈ Set.Icc (a i) (b i) ∧
      0 < roots i ∧ f i (roots i) = 0 := by
  have h : ∀ i, ∃ t ∈ Set.Icc (a i) (b i), f i t = 0 := by
    intro i
    have u := (bounds i).2
    exact intermediate_value_Icc' u (cont i) (show 0 ∈ Set.Icc (f i (b i)) (f i (a i)) from
      ⟨by linarith [(sandwich i (b i) ⟨u,le_rfl⟩).2],
       by linarith [(sandwich i (a i) ⟨le_rfl,u⟩).1]⟩)
  choose t ht he using h
  exact ⟨t,fun i => ⟨ht i,(bounds i).1.trans_le (ht i).1,he i⟩⟩
end Sharing

namespace Sharing
theorem liftSchur {E F : Type} (A : F → F → ℝ) (J : F → F → ℝ)
    (D I : E → E → ℝ) (K : E → F) (R : ℝ → F → F)
    (inv : ∀ t : ℝ, 0 < t → ∀ u z, A (R t u) z + t * J (R t u) z = J u z)
    (t : ℝ) (ht : 0 < t) (v : E)
    (null : ∀ y, D v y - t * I v y = J (R t (K v)) (K y)) :
    ∃ x, (∀ z, -A x z + J (K v) z = t * J x z) ∧
      ∀ y, -J x (K y) + D v y = t * I v y := by
  exact ⟨R t (K v),fun z => by linarith [inv t ht (K v) z],fun y => by linarith [null y]⟩
end Sharing
