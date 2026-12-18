module

public import MandelbrotArea.RimReturnEntry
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
# Expansion of all first entrance maps with any fixed buffer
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

public lemma center_distance (s : InfiniteReturns c) (b : 0 < d) (t : d ≤ L)
    (a : Chart c d m (linear d) g) (u : r < 1) (w : ‖v‖ ≤ r)
    (e : dist (g v) c ≤ (C*L)^2) :
    dist (g 0) c ≤ (stretch r * (C^2+2048^2)+2048^2) * L^2 := by
  obtain ⟨y,q,h⟩ := Backward.protected_point a b (no_short s _ _ le_rfl)
  have p := (a.source.opposite q (w.trans_lt u)).trans
    (mul_le_mul_of_nonneg_right (stretch_mono (norm_nonneg _) w u) dist_nonneg)
  have k : 0 ≤ stretch r := sq_nonneg _
  have D : dist y c ≤ (2048*L)^2 :=
    h.le.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left t (by norm_num)) 2)
  have M : dist (g v) y ≤ (C*L)^2 + (2048*L)^2 :=
    (dist_triangle_right _ _ _).trans (add_le_add e D)
  linarith only [dist_triangle (g 0) y c,D,p,mul_le_mul_of_nonneg_left M k]

public lemma slope_inside (a : Chart c d m (linear d) g) (p : 0 < d)
    (u : r < 1) (w : ‖v‖ ≤ r) :
    (1-r)^3 * d ≤ 2 * ‖mulAt c (g v) m‖ * ‖deriv g 0‖ := by
  have b := w.trans_lt u
  have z := a.slope (mem_ball_zero_iff.mpr b)
  have e : deriv (linear d) v = (d:ℂ) := by
    change deriv (fun y : ℂ ↦ (d:ℂ)*y) v = (d:ℂ)
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul (d:ℂ)).deriv
  rw [e,Complex.norm_real,Real.norm_of_nonneg p.le] at z
  have x := (le_div_iff₀ (pow_pos (sub_pos.mpr b) 3)).mp
    (Univalent.derivative_upper a.source.ana a.source.inj b)
  have y : ‖deriv g v‖ * (1-r)^3 ≤ ‖deriv g 0‖ * 2 :=
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr u.le)
      (by linarith only [w]) 3) (norm_nonneg (deriv g v))).trans x).trans
      (mul_le_mul_of_nonneg_left (by linarith only [b]) (norm_nonneg _))
  rw [← z]
  linarith only [mul_le_mul_of_nonneg_left y (norm_nonneg (mulAt c (g v) m))]

/-- The factor L times the derivative diverges uniformly as L decreases.
The initial point x may equal c. -/
public theorem Missing.large (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : r < 1) (p : 0 < α) (q : α < 1)
    (C : ℝ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x}, 0 < L → L < δ →
      ‖(quad c)^[m] x‖ ≤ r * (α*L) → (∀ j < m, A*L ≤ ‖(quad c)^[j] x‖) →
      dist x c ≤ (C*L)^2 → K ≤ L * ‖mulAt c x m‖ := by
  let T := stretch r * (C^2+2048^2)+2048^2
  have b : 0 ≤ stretch r := sq_nonneg _
  have y : 1 ≤ T := by
    unfold T
    have w : 0 ≤ stretch r * (C^2+2048^2) := by positivity
    linarith only [w]
  have l := sub_pos.mpr u
  obtain ⟨δ,d,h⟩ := a.entry s t u p q
  obtain ⟨ε,e,W⟩ := a.slopes y (show 0 < (1-r)^3 * α / (2*K) by positivity)
  refine ⟨min δ ε,lt_min d e,?_⟩
  intro L m x o f z h₀ w
  have j : 0 < α*L := by positivity
  have v : ‖(quad c)^[m] x / ((α*L:ℝ):ℂ)‖ ≤ r := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg j.le,div_le_iff₀ j]
    exact z
  obtain ⟨g,H,J,M⟩ := h o (lt_min_iff.mp f).1 v (by
    rw [linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr j.ne')]) h₀
  have Y : α*L ≤ L := mul_le_of_le_one_left o.le q.le
  have d₀ : dist (g 0) c ≤ (T*L)^2 := by
    rw [mul_pow]
    exact (center_distance s j Y H u v (J.symm ▸ w : dist _ c ≤ (C*L)^2)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [y] : T ≤ T^2) (sq_nonneg _))
  have X := W o (lt_min_iff.mp f).2 j Y H M d₀
  have N := slope_inside H j u v
  rw [J] at N
  have E := N.trans (mul_le_mul_of_nonneg_left X (by positivity))
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)] at E
  apply le_of_mul_le_mul_left _ (show 0 < (1-r)^3 * α * (2*L) by positivity)
  linarith only [E]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
