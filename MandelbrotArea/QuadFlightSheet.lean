module

public import MandelbrotArea.QuadFlightArea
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
# Local comparison and packing of disjoint levels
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
public lemma sheet (m : MeasurableSet U) (j : InjOn (quad c) U)
    (x : U ⊆ ball 0 4) (y : quad c '' U ⊆ ball 0 4)
    (u : IntegrableOn F (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (s : Pushforward.Sends c F (fun z ↦ F z - G z)) :
    IntegrableOn (localCost c F) U ∧ (∫ z in U, localCost c F z) ≤
      (∫ z in U, Cutoff.loss F z) + 2*(∫ z in quad c '' U, ‖G z‖) := by
  have d := transport m j (u.mono_set y)
  have b := u.mono_set x
  have h : IntegrableOn (localCost c F) U := (b.norm.add (d.sub b).norm).sub d.norm
  obtain ⟨e,l⟩ := change (c:=c) (i:=1) m (by rwa [iterate_one])
    (ϕ:=fun z ↦ ‖G z‖) (by rw [iterate_one]; exact (v.mono_set y).norm)
  rw [iterate_one] at l
  have t := (loss_integrable u).mono_set x
  refine ⟨h,?_⟩
  apply (setIntegral_mono_ae h (t.add (e.const_mul 2)) (step s)).trans
  simp only [Pi.add_apply]
  rw [integral_add t (e.const_mul 2),integral_const_mul,l]

@[expose] public def level (c : ℂ) (U : Set ℂ) (i : ℕ) := ((quad c)^[i]) '' U

public lemma next (c : ℂ) (U : Set ℂ) (i : ℕ) :
    level c U (i+1) = quad c '' level c U i := by
  rw [level,iterate_succ',image_comp,level]

public lemma packing {V : ℕ → Set ℂ}
    (m : ∀ i < p, MeasurableSet (V i)) (b : ∀ i < p, V i ⊆ ball 0 4)
    (d : ∀ i j, i < j → j < p → Disjoint (V i) (V j))
    (h : IntegrableOn ϕ (ball 0 4)) (e : ∀ z, 0 ≤ ϕ z) :
    (∑ i ∈ Finset.range p, ∫ z in V i, ϕ z) ≤ ∫ z in ball 0 4, ϕ z := by
  have a : (↑(Finset.range p) : Set ℕ).Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
    intro i hi j hj ij
    rcases lt_or_gt_of_ne ij with k|k
    · exact d i j k (Finset.mem_range.mp hj)
    exact (d j i k (Finset.mem_range.mp hi)).symm
  rw [← integral_biUnion_finset _ (s:=V) (fun i l ↦ m i (Finset.mem_range.mp l)) a
    (fun i l ↦ h.mono_set (b i (Finset.mem_range.mp l)))]
  have u : (⋃ i ∈ Finset.range p, V i) ⊆ ball 0 4 :=
    iUnion₂_subset fun i l ↦ b i (Finset.mem_range.mp l)
  exact setIntegral_mono_set h (Eventually.of_forall e) (Eventually.of_forall fun _ ↦ @u _)

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
