module

public import MandelbrotArea.SurgeryCauchyIdentity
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
# Exterior values at every frequency for every invariant functional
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

/-- The exterior generating function, with a time frequency on the unit circle. -/
@[expose] public def symbol (c w t : ℂ) := ∑' n : ℕ, t^n * charge c w n 0

public lemma sum_symbol (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : ‖t‖=1) :
    Summable (fun n : ℕ ↦ t^n * charge c w n 0) := by
  have h : ∀ i : ℕ, ‖t^i‖ ≤ 1 := fun i ↦ by rw [norm_pow,p,one_pow]
  simpa only [Nat.zero_add] using absolute s a (b:=fun i ↦ t^i) h 0 0

public lemma frequency (c w t : ℂ) :
    output c w (fun i ↦ t^i) = symbol c w t • (fun i : ℕ ↦ t^i) := by
  ext1 i
  simp only [output,symbol,Pi.smul_apply,smul_eq_mul,← tsum_mul_right]
  exact tsum_congr fun n ↦ by rw [pow_add]; ring

public theorem evaluation {L : Dual} (s : c ∈ M) (a : 5 ≤ ‖w‖) (v : Invariant c δ L)
    (p : ‖t‖=1) :
    L (fun i ↦ t^i * (w-critical i c)⁻¹) = symbol c w t * L (fun i ↦ t^i) := by
  have h : Obstruction.Limited (fun i ↦ t^i) :=
    ⟨1,zero_le_one,fun i ↦ by rw [norm_pow,p,one_pow]⟩
  rw [law s a v h,frequency,map_smul,smul_eq_mul]

public theorem constant {L : Dual} (s : c ∈ M) (a : 5 ≤ ‖w‖) (v : Invariant c δ L) :
    L (fun i ↦ (w-critical i c)⁻¹) = symbol c w 1 := by
  have u := evaluation s a v (t:=1) norm_one
  simp only [one_pow,one_mul] at u
  rw [show (fun _ : ℕ ↦ (1:ℂ)) = 1 from rfl,v.one,mul_one] at u
  exact u
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
