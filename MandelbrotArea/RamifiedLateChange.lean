module

public import MandelbrotArea.RamifiedJumpNear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A fixed later step cannot be the first substantial increase
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public theorem late_change (l : 0 < j) (v : 0 < ε) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ {c z : ℂ} {n : ℕ}, InfiniteReturns c → j+1 < n →
      (quad c)^[n] z = 0 → ‖z‖ < b → radius c z n j ≤ (1+δ)*reach c z n →
      radius c z n (j+1) ≤ (1+ε)*radius c z n j := by
  obtain ⟨η,t,k⟩ := deep_images l
  let r := min ε (1/2)
  have p : 0 < r := lt_min v (by norm_num)
  let L := max 1 (max (2/r) (9/(η^2*r)))
  have L₀ : 1 ≤ L := le_max_left _ _
  have L₁ : 0 < L := one_pos.trans_le L₀
  have L₂ : 2 ≤ r*L := (div_le_iff₀' p).mp ((le_max_left _ _).trans (le_max_right _ _))
  have L₃ : 9 ≤ η^2*r*L :=
    (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans (le_max_right _ _))
  let δ := 1/(2*L)
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨b,y,h⟩ := k δ d
  refine ⟨δ,b,d,y,?_⟩
  intro c z n s m e w a
  by_contra! o
  have n₀ : 0 < n := by omega
  have u := positive s n₀ e
  have j₀ := monotone_radius e s.exceptional_mem.2 (Nat.zero_le j) (by omega)
  rw [radius_zero] at j₀
  have o₀ : (1+r)*radius c z n j < radius c z n (j+1) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) _)
      (u.le.trans j₀)) o
  obtain ⟨q,q'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-j ≠ 0)
  have e' := remains e (by omega : j ≤ n)
  rw [radius_step] at o₀
  change (1+r)*reach c ((quad c)^[j] z) (n-j) < _ at o₀
  rw [q'] at o₀
  rw [q'] at e'
  obtain ⟨H,h'⟩ := stops s (Nat.succ_pos q) e'
  obtain ⟨f,f₀,f₁,f₂⟩ := long_disk s h' e' (by omega) p (min_le_right _ _) o₀
  have d₀ : dist c (central H).val = radius c z n j := by rw [radius,q',h'.dist_eq]
  obtain ⟨D,t'⟩ := segment (dist_pos.mp (center_dist_pos s.exceptional_mem.2 H)) L₀
  have m₀ := fraction t' u (d₀.le.trans a)
  obtain ⟨R,g,g₀,g₁,g₂,g₃⟩ := h s n₀ e w m₀
  have R₀ := le_csSup (bounded c z n₀) (show Regular c z n R from ⟨g,g₀,g₁⟩)
  have R₁ : R ≤ (1+r)*dist c (central H).val := by
    rw [d₀]
    exact (R₀.trans j₀).trans (le_mul_of_one_le_left (u.le.trans j₀) (by linarith only [p]))
  have b₀ := long_near f₂ t' (size_center H) L₂ L₃
  rw [lift_image g₀ g₁ q' f₀ f₁ R₁ g₂,offset_sq] at b₀
  exact b₀.not_gt (pow_lt_pow_left₀ g₃ t.le (by decide : 2 ≠ 0))

end
end MandelbrotArea.Periods.Ramified
