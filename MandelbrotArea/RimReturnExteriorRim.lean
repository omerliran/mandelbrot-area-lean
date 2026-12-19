module

public import MandelbrotArea.RimReturnExteriorMass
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
# Area cost at a fixed outer collar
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

@[expose] public def slack : ℝ := 1/16777216

@[expose] public def rim (U : Set ℂ) (r : ℝ) := U \ ball 0 ((1-slack)*r)

public lemma measurable (m : MeasurableSet U) (r : ℝ) : MeasurableSet (rim U r) :=
  m.diff measurableSet_ball

public lemma half (s : 0 ≤ r) : r/2 ≤ (1-slack)*r := by
  unfold slack
  linarith only [s]

public lemma thin (s : Couple c r slack U) :
    262144*volume.real (rim U r) ≤ r^2/4 := by
  have p := s.nice.pos
  have b : ball (0:ℂ) ((1-slack)*r) ⊆ ball 0 ((1+slack)*r) :=
    ball_subset_ball (by unfold slack; linarith only [p])
  have z := measureReal_mono (μ:=volume)
    (show rim U r ⊆ ball 0 ((1+slack)*r) \ ball 0 ((1-slack)*r)
      from fun _ t ↦ ⟨s.edge t.1,t.2⟩)
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  rw [measureReal_sdiff b measurableSet_ball measure_ball_lt_top.ne,
    ball_area _ (by unfold slack;linarith only [p]),
    ball_area _ (by unfold slack;linarith only [p])] at z
  unfold slack at z
  linarith only [z,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg r)]

public lemma small (s : Couple c r slack U) (i : IntegrableOn F (ringSet r U))
    (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    4*(∫ z in source c U (rim U r) \ ball 0 (r/2), ‖F z‖) ≤
      ∫ y in ringSet r U, ‖F y‖ := by
  have v := outer s (measurable s.nice.opened.measurableSet r) sdiff_subset i h
  have z := mul_le_mul_of_nonneg_right (thin s)
    (show 0 ≤ ∫ y in ringSet r U, ‖F y‖ from integral_nonneg (fun _ ↦ norm_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos s.nice.pos)
  linarith only [v,z]

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
