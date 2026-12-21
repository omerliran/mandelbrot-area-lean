module

public import MandelbrotArea.SurgeryFourierPositionLimit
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
# First moments for every residue class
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

/-- The first moment in the residue class j, determined by the trace data. -/
@[expose] public def location (c t : ℂ) (q j : ℕ) :=
  extract t q j (fun k ↦ 2*c*response c (t^k)/(2-t^k))

public lemma extract_position (p : IsPrimitiveRoot t q) (l : j < q) (c : ℂ)
    (h : Separate (n+1) F) :
    extract t q j (fun k ↦ position c (t^k) F) =
      part (fun i ↦ mask c F i * (dyn c i)⁻¹ * critical i c) n q j := by
  simp_rw [fun k ↦ position_mask c (t^k) h,combine (by omega : 0 < q) p]
  exact invert p l _

public theorem located (s : InfiniteReturns c) (e : 0 < δ) (a : Witness c δ N S)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (l : j < q) :
    Tendsto (fun n ↦ part (fun i ↦ mask c (S n) i * (dyn c i)⁻¹ * critical i c)
      (N n) q j / shifted c (S n) 0) atTop (𝓝 (location c t q j)) := by
  have H (k : ℕ) (_ : k ∈ Finset.range q) :=
    (position_limit s e a v (t:=t^k) (by rw [norm_pow,p.norm'_eq_one v.pos.ne',one_pow])
      (by rw [pow_right_comm,p.pow_eq_one,one_pow])).mul_const (conj ((t^k)^j))
  refine ((tendsto_finsetSum _ H).div_const (q:ℂ)).congr' ?_
  filter_upwards with n
  rw [← extract_position p l c (a.separate n),extract,div_right_comm]
  simp only [Finset.sum_div,div_mul_eq_mul_div]
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
