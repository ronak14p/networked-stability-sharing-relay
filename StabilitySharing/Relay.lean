import Mathlib
noncomputable section
namespace Sharing
variable (A C k w s : ℝ)

def X := A^3/(A+C)
def Y := C^3/(A+C)
def L := k^2+w^2-A^2+A*C-C^2
def H := A*w^2-C*k^2+A*C*(A-C)

theorem tuning (u : 0 < A) (v : 0 < C) :
    L A C (√(X A C)) (√(Y A C)) = 0 ∧ H A C (√(X A C)) (√(Y A C)) = 0 := by
  unfold L H X Y
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  constructor <;> field_simp <;> ring

theorem relayPolynomial (l : L A C k w = 0) (h : H A C k w = 0) (t : ℝ) :
    (t+s+A)*((t+s-(A-C))*(t+s-C)+w^2)+k^2*(t+s-C) = (t+s)^3 := by
  unfold L at l
  unfold H at h
  linear_combination (t+s)*l + h

theorem routh (hs : 0 < s) : 0 < 3*s ∧ 0 < 3*s^2 ∧ 0 < s^3 ∧ s^3 < 3*s*(3*s^2) := by
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  nlinarith [pow_pos hs 3]

abbrev V3 := ℝ × ℝ × ℝ
def N (v : V3) : V3 :=
  (-A*v.1+k*v.2.1, -k*v.1+(A-C)*v.2.1+w*v.2.2, -w*v.2.1+C*v.2.2)

theorem nilpotent (l : L A C k w = 0) (h : H A C k w = 0) (v : V3) :
    N A C k w (N A C k w (N A C k w v)) = 0 := by
  have ch : N A C k w (N A C k w (N A C k w v)) =
      -(L A C k w) • N A C k w v - (H A C k w) • v := by
    ext <;> simp [N,L,H] <;> ring
  rw [ch,l,h]
  simp

def q (v : V3) := v.1^2+v.2.1^2+v.2.2^2
def dot3 (v u : V3) := v.1*u.1+v.2.1*u.2.1+v.2.2*u.2.2
def energy (v u r : V3) := s^4*q v + s^2*q u + q r
def deriv3 (v u r : V3) := 2*(s^4*dot3 v (u-s • v) +
  s^2*dot3 u (r-s • u) + dot3 r (0-s • r))

theorem qpos (v : V3) : 0 ≤ q v := by unfold q; positivity

theorem relayLyapunov (hs : 0 < s) (v u r : V3) (hv : 0 < q v) :
    0 < energy s v u r ∧ deriv3 s v u r < 0 := by
  have hu := qpos u
  have hr := qpos r
  constructor
  · unfold energy
    positivity
  have id : -deriv3 s v u r =
      s^5*q v + s*q r + s^3*q (s • v-u) + s*q (s • u-r) := by
    simp [deriv3,dot3,q]
    ring
  have h₁ := qpos (s • v-u)
  have h₂ := qpos (s • u-r)
  exact neg_pos.mp (id.symm ▸ (by positivity : 0 < s^5*q v + s*q r +
    s^3*q (s • v-u) + s*q (s • u-r)))

theorem chainRule (v : V3) :
    N A C k w (N A C k w v - s • v) =
      N A C k w (N A C k w v) - s • N A C k w v := by
  ext <;> simp [N] <;> ring

theorem synthesis (m a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : a+b < m) :
    let r := (m-a-b)/3
    let g := √(X (m-r) (b+r))
    let f := √(Y (m-r) (b+r))
    0 < r ∧ 0 < g ∧ 0 < f ∧
    (∀ t : ℝ, (t+m)*((t-a)*(t-b)+f^2)+g^2*(t-b) = (t+r)^3) ∧
    ∀ v, N (m-r) (b+r) g f (N (m-r) (b+r) g f (N (m-r) (b+r) g f v)) = 0 := by
  intro r g f
  have hr : 0 < r := by unfold r; linarith
  have hu : 0 < m-r := by unfold r; linarith
  have hv : 0 < b+r := by positivity
  obtain ⟨l,h⟩ := tuning (m-r) (b+r) hu hv
  refine ⟨hr, by unfold g X; positivity, by unfold f Y; positivity, ?_,
    nilpotent _ _ _ _ l h⟩
  intro t
  have e := relayPolynomial (m-r) (b+r) g f r l h t
  rw [show t+r+(m-r) = t+m by ring, show t+r-(m-r-(b+r)) = t-a by unfold r; ring,
    show t+r-(b+r) = t-b by ring] at e
  exact e
end Sharing

namespace Sharing
noncomputable section
def gram (A C k w s : ℝ) (x y : V3) :=
  let n := N A C k w
  s^4*dot3 x y + s^2*dot3 (n x) (n y) + dot3 (n (n x)) (n (n y))

theorem gramCertificate (A C k w s : ℝ) (hs : 0 < s) (l : L A C k w = 0)
    (h : H A C k w = 0) (v : V3) (hv : 0 < q v) :
    0 < gram A C k w s v v ∧
    2 * gram A C k w s v (N A C k w v - s • v) < 0 := by
  have r := relayLyapunov s hs v (N A C k w v) (N A C k w (N A C k w v)) hv
  constructor
  · simpa only [gram,dot3,energy,q,pow_two] using r.1
  · unfold gram
    dsimp only
    rw [chainRule,chainRule,nilpotent _ _ _ _ l h]
    exact r.2
end
end Sharing
