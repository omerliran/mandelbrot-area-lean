module

public import MandelbrotArea.RimReturnExteriorOverlap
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
# Uniform integrability under exterior first returns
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

namespace Domains

public lemma sweep (J : Finset ↑(domains c r U)) (i : IntegrableOn F (ringSet r U)) :
    (∑ D ∈ J, share r U (map D)*(∫ y in window r U (map D), ‖F y‖)) ≤
      64*(∫ y in ringSet r U, ‖F y‖) := by
  have w (D : ↑(domains c r U)) :
      Integrable (weightedValue D F) (volume.restrict (ringSet r U)) :=
    (i.norm.const_mul _).indicator measurableSet_ball
  have b (D : ↑(domains c r U)) : (∫ y in ringSet r U, weightedValue D F y) =
      share r U (map D)*(∫ z in window r U (map D), ‖F z‖) := by
    unfold weightedValue
    rw [setIntegral_indicator (show MeasurableSet (window r U (map D)) from measurableSet_ball),inter_eq_right.mpr (spec D).1.window_sub,
      integral_const_mul]
  have u := integral_mono (integrable_finsetSum J fun D _ ↦ w D)
    (i.norm.const_mul (64:ℝ)) (fun z ↦ weighted J F z)
  rw [integral_finsetSum J (fun D _ ↦ w D),integral_const_mul] at u
  simpa only [b] using u

public lemma finite (J : Finset ↑(domains c r U)) (q : MeasurableSet E) (a : E ⊆ U)
    (i : IntegrableOn F (ringSet r U)) (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    r^2*(∑ D ∈ J, (∫ z in map D '' E, ‖F z‖)) ≤
      262144*volume.real E*(∫ y in ringSet r U, ‖F y‖) := by
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=J) (fun D _ ↦ (spec D).1.estimate q a i h)).trans
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (sweep J i) (measureReal_nonneg (μ:=volume) (s:=E))]

@[expose] public def target (c : ℂ) (r : ℝ) (U E : Set ℂ) :=
  ⋃ D : ↑(domains c r U), map D '' E

public lemma target_subset (c : ℂ) (r : ℝ) (a : E ⊆ U) :
    target c r U E ⊆ ringSet r U :=
  iUnion_subset fun D ↦ inside D a

public theorem density (c : ℂ) (q : MeasurableSet E) (a : E ⊆ U)
    (i : IntegrableOn F (ringSet r U)) (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    r^2*(∫ z in target c r U E, ‖F z‖) ≤
      262144*volume.real E*(∫ y in ringSet r U, ‖F y‖) := by
  have d : Pairwise (Function.onFun Disjoint (fun D : ↑(domains c r U) ↦ map D '' E)) :=
    fun _ _ e ↦ branches e a
  have u := hasSum_integral_iUnion (fun D ↦ measurable D q a) d
    (i.mono_set (target_subset c r a)).norm
  exact le_of_tendsto (u.const_mul (r^2)) (Eventually.of_forall fun J ↦ finite J q a i h)

end Domains

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
