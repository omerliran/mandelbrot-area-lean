module

public import MandelbrotArea.SurgeryFunctionalLaw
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
# A uniform obstruction even after discarding initial horizons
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
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def residualTest (c : ℂ) (a : ℕ → ℂ) := transfer c a + 1 - a

public theorem residual_cost (c : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    costSum c (residualTest c a) n = defect c a n := by
  induction n with
  | zero => simp [costSum,residualTest,transfer,defect,dyn,orbit]
  | succ n ih =>
    rw [costSum,Finset.sum_range_succ,← costSum,ih,defect]
    simp only [residualTest,Pi.add_apply,Pi.sub_apply,Pi.one_apply,transfer,miss]

public lemma obstruction {L : Dual} (e : 0 < δ) (h : Invariant c δ L) (u : Limited a)
    (v : 0 ≤ R) (w : ∀ᶠ n in atTop, defect c a n ≤ R * Renorm.weights c n) :
    δ ≤ R := by
  have b := h.dominated (a:=residualTest c a) v (by simpa only [residual_cost] using w)
  rw [residualTest,map_sub,map_add,h.fixed u,h.one,add_sub_cancel_left,norm_one,
    one_le_div e] at b
  exact b

/-- The initial part of the orbit creates no extra obstruction. -/
@[expose] public def Late (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ a, Limited a ∧ ∀ᶠ n in atTop, defect c a n ≤ ε * Renorm.weights c n

public theorem late (h : Coherent c) : Late c := by
  intro ε u
  obtain ⟨R,b,a,v,w⟩ := h ε u
  exact ⟨a,⟨R,zero_le_one.trans b,v⟩,Eventually.of_forall w⟩
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
