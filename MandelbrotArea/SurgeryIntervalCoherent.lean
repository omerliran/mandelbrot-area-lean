module

public import MandelbrotArea.SurgeryIntervalEnergy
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
# The simultaneous approximation and the distance to centers at each earlier cutoff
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


public theorem decay (s : InfiniteReturns c) (h : ¬ Coherent c) (e : 0 < ε) :
    ∃ L > 0, ∀ q ≥ L, ∀ U V, Level c q U V → ∀ t : ℂ, IsPrimitiveRoot t q →
      (∑ k ∈ Finset.range q, ‖response c (t^k)‖^2) ≤ q * ε := by
  obtain ⟨δ,d,N,S,v⟩ := witness s (fun y ↦ h (Intervals.single s y))
  exact witness_energy s d v e

/-- A bounded subsequence of real off-multiple traces yields a
uniformly bounded approximate parameter derivative at each tolerance.
It works at every horizon simultaneously. -/
public theorem coherent (s : InfiniteReturns c)
    (h : ∀ L : ℕ, ∃ q ≥ L, ∃ U V, Level c q U V ∧ realTrace c q ≤ R) :
    Coherent c := by
  by_contra g
  obtain ⟨L,_,d⟩ := decay s g (show 0 < Real.exp (-(2*R))/2 by positivity)
  obtain ⟨q,l,U,V,v,u⟩ := h L
  have b := Complex.isPrimitiveRoot_exp q v.pos.ne'
  have j := le_of_mul_le_mul_left ((response_energy s v b).trans (d q l U V v _ b))
    (by exact_mod_cast v.pos : (0:ℝ) < q)
  have k := Real.exp_le_exp.mpr (show -(2*R) ≤ -(2 * realTrace c q) by linarith)
  linarith only [k,j,Real.exp_pos (-(2*R))]

open Renorm.Visits.Punctures.Contacts Ramified.Landing.FullPull.Gap

public theorem earlier (s : InfiniteReturns c)
    (h : ∀ L : ℕ, ∃ q ≥ L, ∃ U V, Level c q U V ∧ realTrace c q ≤ R)
    (b : 1 ≤ B) (A : ℝ) :
    ∃ d > 0, ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      A * ‖critical k c‖ ^ 2 < Renorm.weights c n * proximity c n :=
  Intervals.clearance s ((criterion s).mp (of_single (coherent s h))) b A
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
