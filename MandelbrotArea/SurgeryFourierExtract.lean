module

public import MandelbrotArea.SurgeryIntervalDistance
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
# The inverse Fourier profile of the response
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

/-- Read a congruence class from q equidistant samples. -/
@[expose] public def extract (t : ℂ) (q j : ℕ) (f : ℕ → ℂ) :=
  (∑ k ∈ Finset.range q, f k * conj ((t^k)^j)) / (q:ℂ)

@[expose] public def profile (c t : ℂ) (q j : ℕ) :=
  extract t q j (fun k ↦ response c (t^k))

@[expose] public def variation (c t : ℂ) (q : ℕ) :=
  ∑ j ∈ Finset.range q, ‖profile c t q j‖

public lemma invert (p : IsPrimitiveRoot t q) (l : j < q) (a : ℕ → ℂ) :
    extract t q j (fun k ↦ ∑ i ∈ Finset.range q, a i * (t^k)^i) = a j := by
  have H (k i : ℕ) :
      a i * (t^k)^i * conj ((t^k)^j) = a i * (t^i*conj (t^j))^k := by
    rw [pow_right_comm t k i,pow_right_comm t k j,mul_pow,map_pow,mul_assoc]
  unfold extract
  simp_rw [Finset.sum_mul,H]
  rw [Finset.sum_comm]
  have V : (∑ i ∈ Finset.range q, ∑ k ∈ Finset.range q, a i * (t^i * conj (t^j))^k) =
      ∑ i ∈ Finset.range q, if i = j then a i * (q:ℂ) else 0 := by
    refine Finset.sum_congr rfl fun i m ↦ ?_
    rw [← Finset.mul_sum,root_square p (Finset.mem_range.mp m) l]
    split <;> simp
  rw [V,Finset.sum_ite_eq' _ j,ite_eq_left (Finset.mem_range.mpr l),
    mul_div_cancel_right₀ _ (by exact_mod_cast (show q ≠ 0 by omega))]

public lemma extract_sample (p : IsPrimitiveRoot t q) (l : j < q) (c : ℂ)
    (h : Separate (n+1) F) :
    extract t q j (fun k ↦ sample c (t^k) F) =
      part (fun i ↦ mask c F i * (dyn c i)⁻¹) n q j := by
  simp_rw [fun k ↦ masked c (t^k) h,combine (by omega : 0 < q) p]
  exact invert p l _
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
