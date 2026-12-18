module

public import MandelbrotArea.RimReturnProjection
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
# Image encounters in arbitrary normalized charts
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- Every point of a separated backward orbit that can be brought to
the critical value with a fixed margin gives a controlled preimage. -/
public theorem rim_slow (s : InfiniteReturns c)
    (p : 0 < R) (a : 0 < κ) (u : r < 1)
    (t : 1 ≤ T) (k : (1+stretch r) * 2048^2 ≤ T^2)
    (h : Chart c R i f g) (l : Away c R i (g 0))
    (d : κ * R^2 ≤ dist (g 0) c)
    (m : ‖v‖ ≤ r) (e : g v = c) :
    ∃ z, quad c z = g 0 ∧ ‖z‖ ≤ T*R ∧
      Slow c z (i+1) (2048*T/((1-r)^2*κ)) T := by
  have b := m.trans_lt u
  have t₀ := zero_lt_one.trans_le t
  obtain ⟨y,q,d₁⟩ := Backward.protected_point h p (no_short s _ _ le_rfl)
  have d₂ := h.source.opposite q b
  rw [e,dist_comm c] at d₂
  have d₃ := d₂.trans (mul_le_mul_of_nonneg_right
    (stretch_mono (norm_nonneg _) m u) dist_nonneg)
  have d₄ : 0 ≤ stretch r := sq_nonneg _
  obtain ⟨z,eq⟩ := Ramified.root c (g 0)
  have z₀ : ‖z‖ ≤ T*R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(square_phase i eq).1,← dist_eq_norm,dist_comm]
    linarith only [d₃,d₁,dist_triangle (g 0) y c,
      mul_le_mul_of_nonneg_left d₁.le d₄,mul_le_mul_of_nonneg_right k (sq_nonneg R)]
  refine ⟨z,eq,z₀,?_,?_,?_⟩
  · rw [iterate_succ_apply,eq,h.solves _ Charts.center_mem,h.base]
  · rintro (_|j) o
    · rw [iterate_zero_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) t
    rw [iterate_succ_apply,eq]
    exact z₀.trans (mul_le_mul_of_nonneg_left
      (show R ≤ ‖(quad c)^[j] (g 0)‖ from by linarith only [l j (by omega),p]) t₀.le)
  have d₅ : (1-r)^2 * (κ * R^2) ≤ ‖deriv g 0‖ := by
    have w := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr b))).mp
      (Univalent.growth h.source.ana h.source.inj b)
    rw [e,← dist_eq_norm,dist_comm c,mul_comm (dist _ _)] at w
    exact (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr u.le)
      (by linarith only [m]) 2) d (by positivity) (sq_nonneg _)).trans
        (w.trans (mul_le_of_le_one_right (norm_nonneg _) b.le))
  have y₁ : ‖mulAt c z (i+1)‖ * ‖deriv g 0‖ ≤ 2*‖z‖*(1024*R) := by
    rw [View.root_weight eq,mul_assoc,h.slope Charts.center_mem]
    exact mul_le_mul_of_nonneg_left (origin_bound h.target h.bound h.base) (by positivity)
  have l₀ := sub_pos.mpr u
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [mul_le_mul_of_nonneg_left d₅ (norm_nonneg (mulAt c z (i+1))),
    y₁,mul_le_mul_of_nonneg_right z₀ p.le]

/-- Uniform in all depths and target maps. -/
public theorem Missing.rim (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < κ) (u : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i f g v}, 0 < R → R < δ → Chart c R i f g →
      Away c R i (g 0) → κ * R^2 ≤ dist (g 0) c → g v = c → r < ‖v‖ := by
  let T := 2048 * (1+stretch r)
  have e : 0 ≤ stretch r := sq_nonneg _
  have t : 1 ≤ T := by unfold T; linarith
  have k : (1+stretch r) * 2048^2 ≤ T^2 := by
    unfold T
    linarith only [e,sq_nonneg (stretch r)]
  have l₀ := sub_pos.mpr u
  have y := zero_lt_one.trans_le t
  have q : ¬Repeats c (2048*T/((1-r)^2*κ)) T :=
    fun z ↦ a ⟨_,_,by positivity,t,z⟩
  unfold Repeats at q
  push Not at q
  obtain ⟨d,b,j⟩ := q
  refine ⟨d/T,by positivity,?_⟩
  intro R i f g v p₀ m h l D E
  by_contra! M
  obtain ⟨z,_,x,Z⟩ := rim_slow s p₀ p u t k h l D M E
  exact j (i+1) (Nat.succ_pos _) z (x.trans_lt (by
    rw [mul_comm];exact (lt_div_iff₀ y).mp m)) Z

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
