module

public import MandelbrotArea.SurgeryTurnCharge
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Double counting the local losses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma column (c : ℂ) (u : ℕ → ℂ) (n : ℕ) (v : j < m) :
    (∑ i ∈ Finset.range (n+1), charge c u (i+j)) ≤ spent c u (n+m) := by
  rw [spent]
  let f := fun i : ℕ ↦ i+j
  have d : Set.InjOn f ↑(Finset.range (n+1)) :=
    fun _ _ _ _ e ↦ Nat.add_right_cancel e
  rw [← Finset.sum_image (f:=charge c u) d]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ charge_nonneg ..)
  intro i h
  obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at k ⊢
  unfold f
  omega

public lemma total (c : ℂ) (u : ℕ → ℂ) (n : ℕ)
    (w : ∀ i, ∃ j < m, ε * ‖dyn c i‖⁻¹ ≤ charge c u (i+j)) :
    ε * Renorm.weights c n ≤ m * spent c u (n+m) := by
  rw [Renorm.weights,Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range m, charge c u (i+j) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨j,l,y⟩ := w i
      exact y.trans (Finset.single_le_sum (f:=fun j ↦ charge c u (i+j))
        (fun _ _ ↦ charge_nonneg ..) (Finset.mem_range.mpr l))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=Finset.range m) (fun j h ↦ column c u n (Finset.mem_range.mp h))
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
