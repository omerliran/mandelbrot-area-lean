module

public import MandelbrotArea.SurgeryNoAtomShift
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
# Excluding two-sided summability at visible orbit points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


/-- No injective bilateral orbit visible from the exterior admits
a nowhere zero summable family of reciprocal derivative weights. -/
public theorem impossible (m : c ∈ M)
    (I : ∀ t : ℤ, ∀ k : ℕ, ‖(quad c)^[k] (u t)‖ ≤ 2)
    (f : ∀ i, u (i+1) = quad c (u i)) (U : Injective u)
    (p : ∀ i, u i ∈ closure {z | Esc c z}) (B : Summable b)
    (d : ∀ i, b i = 2*u i*b (i+1)) (k : ∀ i, b i ≠ 0) : False := by
  obtain ⟨a,⟨t,r⟩,A,Z⟩ := annihilator B
  let e := Equiv.intEquivNat.symm
  have Y := shifted m I f B d A Z e 0
  have G : Inside c (u ∘ e) := fun i ↦ I (e i)
  have W := (Y.atom m G (p (e (e.symm t)))).tsum_eq
  rw [tsum_eq_single (e.symm t),Function.comp_apply,ite_eq_left rfl] at W
  · simp only [e.apply_symm_apply,Nat.cast_zero,add_zero] at W
    exact mul_ne_zero (k t) r W
  intro i l
  exact ite_eq_right (fun v ↦ l (e.injective (U v)))
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
