module

public import MandelbrotArea.SurgeryCauchyFrequency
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
# Exterior transforms in each return class
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Transform of one Cauchy kernel in one return class. -/
@[expose] public def piece (c t : ℂ) (q j : ℕ) (w : ℂ) :=
  ∑ r ∈ Finset.range q, output c w (fiber q j 1) r * profile c t q r

public lemma periodic (c w : ℂ) (q j : ℕ) (i : ℕ) :
    output c w (fiber q j 1) (i%q) = output c w (fiber q j 1) i := by
  unfold output
  refine tsum_congr fun n ↦ ?_
  simp only [fiber,Nat.mod_add_mod,Pi.one_apply]

public theorem class_value (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (b : Realizes c N S L) (v : Level c q U V) (p : IsPrimitiveRoot t q)
    (a : 5 ≤ ‖w‖) (j : ℕ) :
    L (fiber q j (fun i ↦ (w-critical i c)⁻¹)) = piece c t q j w := by
  have u : fiber q j (fun i ↦ (w-critical i c)⁻¹) =
      fun i ↦ fiber q j 1 i * (w-critical i c)⁻¹ := by
    ext1 i
    simp [fiber,ite_mul]
  rw [u,law s.exceptional_mem.1 a (Obstruction.law s e h b)
    (fiber_limited q j (a:=1) limited_one)]
  have y := TurningGap.value_periodic s e h b v p (output c w (fiber q j 1))
  simp_rw [periodic] at y
  exact y

public lemma class_zero (c w : ℂ) (q j : ℕ) (i : ℕ) :
    output c w (fiber q j 1) i =
      ∑' n : ℕ, if (i+n)%q = j then charge c w n 0 else 0 := by
  simp only [output,fiber,Pi.one_apply,ite_mul,one_mul,zero_mul]
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
