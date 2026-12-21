module

public import MandelbrotArea.SurgeryNoAtomTransfer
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
# Convolution turns translations into a sequence of pushforwards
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


/-- A bounded sequence killing all forward convolutions gives a
family of transforms with one common bound on the absolute residues. -/
public theorem shifted (m : c ∈ M)
    (I : ∀ t : ℤ, ∀ k : ℕ, ‖(quad c)^[k] (u t)‖ ≤ 2)
    (f : ∀ i, u (i+1) = quad c (u i)) (B : Summable b)
    (d : ∀ i, b i = 2*u i*b (i+1)) (A : ∀ t, ‖a t‖ ≤ 1)
    (Z : ∀ n, test b a n = 0) (e : ℕ ≃ ℤ) (j : ℕ) :
    Silent (u ∘ e) (fun i ↦ b (e i)*a (e i+j)) := by
  let v := fun (n i : ℕ) ↦ b (e i)*a (e i+n)
  have H : Summable (b ∘ e) := e.summable_iff.mpr B
  have C (n i : ℕ) : ‖v n i‖ ≤ ‖(b ∘ e) i‖ := by
    unfold v
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (A _)
  have G : Inside c (u ∘ e) := fun i ↦ I (e i)
  refine silent m H C G (fun n ↦ ?_) j
  have S : HasSum (v n) 0 := by
    rw [← show ∑' i, v n i = 0 from
      (e.tsum_eq (fun t ↦ b t*a (t+n))).trans (Z n)]
    exact (small H C n).of_norm.hasSum
  let g := (e.trans (Equiv.addRight 1)).trans e.symm
  have K (i : ℕ) : e (g i) = e i+1 := by simp [g]
  refine transfer m G S (small H C (n+1)).of_norm g (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [comp_apply,K,f]
  simp only [v,K,comp_apply,Nat.cast_add_one]
  rw [d (e i),show e i+((n:ℤ)+1) = e i+1+n by omega,mul_assoc]
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
