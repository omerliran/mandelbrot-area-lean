module

public import MandelbrotArea.SurgeryFourierCost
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
# Recovering the response and the total mass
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


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Fourier inversion in the other direction. -/
public theorem synthesize (p : IsPrimitiveRoot t q) (l : k < q) (a : ℕ → ℂ) :
    (∑ i ∈ Finset.range q, extract t q i a * (t^k)^i) = a k := by
  have H (i j : ℕ) :
      a j * conj ((t^j)^i) * (t^k)^i = a j * (t^k * conj (t^j))^i := by
    rw [mul_pow,map_pow]
    ring
  unfold extract
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,H]
  rw [← Finset.sum_div,Finset.sum_comm]
  have V : (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q, a j * (t^k * conj (t^j))^i) =
      ∑ j ∈ Finset.range q, if k = j then a j * (q:ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j m ↦ ?_
    rw [← Finset.mul_sum,root_square p l (Finset.mem_range.mp m)]
    split <;> simp
  rw [V,Finset.sum_ite_eq _ k,ite_eq_left (Finset.mem_range.mpr l),
    mul_div_cancel_right₀ _ (by exact_mod_cast (show q ≠ 0 by omega))]

public theorem value (p : IsPrimitiveRoot t q) (g : 0 < q) (c : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range q, profile c t q i * (t^k)^i = response c (t^k) := by
  have V := synthesize p (Nat.mod_lt k g) (fun i ↦ response c (t^i))
  have W : t^(k%q) = t^k := by rw [p.eq_orderOf,pow_mod_orderOf]
  simp only [W] at V
  exact V

public lemma total (p : IsPrimitiveRoot t q) (g : 0 < q) (c : ℂ) :
    ∑ i ∈ Finset.range q, profile c t q i = 1 := by
  have V := value p g c 0
  have W : change c 1 = fun _ ↦ 0 := by
    ext i
    simp [change,rotationTerm]
  simpa only [pow_zero,one_pow,mul_one,response,W,tsum_zero,Complex.exp_zero] using V
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
