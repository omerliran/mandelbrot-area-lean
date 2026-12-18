module

public import MandelbrotArea.QuadFlightTower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A loss bound over the tower independent of its height
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
namespace Tower
variable (τ : Tower c p U)
include τ

public lemma charge (u : IntegrableOn F (ball 0 4))
    (v : IntegrableOn G (ball 0 4))
    (s : Pushforward.Sends c F (fun z ↦ F z - G z)) (l : i < p) :
    IntegrableOn (pull c i (localCost c F)) U ∧
    (∫ z in U, pull c i (localCost c F) z) ≤
      (∫ z in level c U i, Cutoff.loss F z) +
      2*(∫ z in level c U (i+1), ‖G z‖) := by
  have b := τ.bounded (i+1) l
  rw [next] at b
  obtain ⟨a,y⟩ := sheet (τ.measurable_level l.le) (τ.one l) (τ.bounded _ l.le) b u v s
  obtain ⟨e,d⟩ := change τ.measurable (τ.inj l.le) a
  rw [next]
  exact ⟨e,d.trans_le y⟩

public theorem estimate (b : Budget c 0 F X) (e : ‖c‖ ≤ 2) :
    let C := fun z ↦ ∑ i ∈ Finset.range p, pull c i (localCost c F) z
    IntegrableOn C U ∧ (∫ z in U, C z) ≤ 4*X := by
  have w := b.loss_le e rfl
  obtain ⟨G,v,s,a⟩ := b.transfer
  simp only [zero_mul,sub_zero] at s
  have l : (∑ i ∈ Finset.range p, ∫ z in level c U i, Cutoff.loss F z) ≤ 2*X :=
    (packing (fun _ h ↦ τ.measurable_level h.le) (fun _ h ↦ τ.bounded _ h.le)
      (fun _ _ f g ↦ τ.disjoint f g.le (by omega)) (loss_integrable b.integrable)
      (loss_nonneg F)).trans w
  have d : (∑ i ∈ Finset.range p, ∫ z in level c U (i+1), ‖G z‖) ≤ X :=
    (packing (V:=fun i ↦ level c U (i+1)) (fun _ h ↦ τ.measurable_level h)
      (fun _ h ↦ τ.bounded _ h)
      (fun _ _ f g ↦ τ.disjoint (Nat.succ_lt_succ f) g (by omega))
      v.norm (fun _ ↦ norm_nonneg _)).trans a
  have r (i) (h : i ∈ Finset.range p) := τ.charge b.integrable v s (Finset.mem_range.mp h)
  have k (i) (h : i ∈ Finset.range p) := (r i h).1
  refine ⟨integrable_finsetSum _ k,?_⟩
  dsimp only
  rw [integral_finsetSum _ k]
  apply (Finset.sum_le_sum fun i h ↦ (r i h).2).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [l,d]

end Tower

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
