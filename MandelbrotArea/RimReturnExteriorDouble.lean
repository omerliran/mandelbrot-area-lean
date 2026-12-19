module

public import MandelbrotArea.RimReturnExteriorSlice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# A doubling estimate independent of inverse derivative sums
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

/-- Control all the holomorphic annulus up to the boundary of the nice set
by the mass in a strictly smaller round annulus and the absolute transfer cost.
No lower bound on the earlier derivatives is needed. -/
public theorem control (e : ‖c‖ ≤ 2) (b : QuadTransfer.Bands.Test.Budget c 0 F X₀)
    (s : Couple c r slack U) (u : U ⊆ ball (0:ℂ) 4)
    (h : AnalyticOnNhd ℂ F (ringSet r U)) (j : d ≤ r/4)
    (l : source c U (rim U r) ⊆ U \ closedBall 0 d) :
    3*(∫ z in U \ closedBall 0 d, ‖F z‖) ≤
      8*(∫ z in slice r d, ‖F z‖) + 4*X₀ := by
  have i := b.integrable.mono_set u
  have y := s.nice.opened.measurableSet
  have t := sweep e b y u (measurable y r) sdiff_subset
  have w : ringSet r U ⊆ U \ closedBall 0 d :=
    fun _ v ↦ ⟨v.1,fun t ↦ v.2 (closedBall_subset_closedBall j t)⟩
  have k : ringSet r U ⊆ U := sdiff_subset
  have g := (small s (i.mono_set k) h).trans
    (setIntegral_mono_set (i.mono_set sdiff_subset).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ m ↦ w m))
  linarith only [outside i s d,inside i s l,t,g]

/-- The round version of the estimate. -/
public theorem doubling (e : ‖c‖ ≤ 2) (b : QuadTransfer.Bands.Test.Budget c 0 F X₀)
    (s : Couple c r slack U) (u : U ⊆ ball (0:ℂ) 4)
    (h : AnalyticOnNhd ℂ F (ringSet r U)) (t : Room c n K ρ T)
    (v : (1+2*K)*‖critical n c‖ < r/2) (p : r ≤ T*‖critical n c‖) :
    3*(∫ z in ball 0 r \ closedBall 0 ‖critical n c‖, ‖F z‖) ≤
      8*(∫ z in slice r ‖critical n c‖, ‖F z‖) + 4*X₀ := by
  have i := b.integrable.mono_set u
  have a : ‖critical n c‖ ≤ r/4 := by
    linarith only [v,mul_le_mul_of_nonneg_right t.scale.one (norm_nonneg (critical n c)),
      norm_nonneg (critical n c)]
  apply le_trans _ (control e b s u h a (gap s t v p))
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (i.mono_set sdiff_subset).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ m ↦ ⟨s.nice.inner m.1,m.2⟩)) (by norm_num)

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
