module

public import MandelbrotArea.SurgeryIntervalTilt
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
# Bounded coefficients of the modulated interval sum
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


@[expose] public def mask (c : ℂ) (F : Finset (ℕ × ℕ)) (i : ℕ) :=
  ∑ l ∈ F, if i ∈ Finset.Ico l.1 l.2 then tilt c l else 0

public lemma mask_le (c : ℂ) (h : Separate n F) (i : ℕ) : ‖mask c F i‖ ≤ 1 := by
  by_cases e : ∃ l ∈ F, i ∈ Finset.Ico l.1 l.2
  · obtain ⟨l,u,v⟩ := e
    rw [mask,Finset.sum_eq_single_of_mem l u,ite_eq_left v]
    · exact direction_norm _
    intro r a b
    apply ite_eq_right
    rw [Finset.mem_Ico] at v ⊢
    rcases h.apart r a l u b with z|z <;> omega
  push Not at e
  rw [mask,Finset.sum_eq_zero (fun l u ↦ ite_eq_right (e l u)),norm_zero]
  exact zero_le_one

public lemma truncate (l : ℕ × ℕ) (a : l.1 ≤ l.2) (v : l.2 ≤ n) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range n, if i ∈ Finset.Ico l.1 l.2 then f i else 0) =
    (∑ i ∈ Finset.range l.2, f i) - ∑ i ∈ Finset.range l.1, f i := by
  have d : (Finset.range n).filter (fun i ↦ i ∈ Finset.Ico l.1 l.2) =
      Finset.Ico l.1 l.2 := by
    ext
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,d,← Finset.sum_range_add_sum_Ico _ a,add_sub_cancel_left]
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
