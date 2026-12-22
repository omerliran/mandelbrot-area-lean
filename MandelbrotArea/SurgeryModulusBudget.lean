module

public import MandelbrotArea.SurgeryModulusDyadic
public import MandelbrotArea.SurgeryModulusBody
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
# Controlling all inverse depths simultaneously as the pole moves
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open Renorm.Julia
open ExteriorKernel
open HolomorphicTests
namespace KernelModulus
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def bill (c w z : ℂ) (δ : ℝ) (n : ℕ) :=
  ∑ x ∈ nodes c w n, room c n x ^ 2 * price δ (dist z x)

public lemma layer (s : c ∈ M) (a : ‖w‖=5) (p : z ∈ body c) (e : 0 < δ)
    (k : 7 ≤ 2^m * δ) (J : Finset ℕ) :
    ∑ n ∈ J, bill c w z δ n ≤ 16 * ((m:ℝ)+1) * δ := by
  unfold bill
  rw [Finset.sum_sigma']
  refine dyadic e ?_ ?_ ?_ (ExteriorKernel.disjoint s a.ge J)
  · exact fun i h ↦ (node_disk s a.ge (Finset.mem_sigma.mp h).2).1
  · exact fun i h ↦ distance s a.ge p (Finset.mem_sigma.mp h).2
  · intro i h
    rw [dist_eq_norm]
    have j : ‖z‖ ≤ 2 := p 0
    apply (norm_sub_le _ _).trans
    linarith only [j,inside (member_bound s) a.ge (Finset.mem_sigma.mp h).2,k,a]

public lemma pair (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : x ∈ body c) (q : y ∈ body c)
    (e : dist x y ≤ δ) (n : ℕ) :
    ‖field c w n x-field c w n y‖ ≤ 128 * (bill c w x δ n + bill c w y δ n) := by
  rw [field,field,bill,bill,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z h ↦ ?_)
  rw [← mul_sub,norm_mul,norm_pow,norm_inv]
  apply le_trans (mul_le_mul_of_nonneg_left
    (cost e (different s a p h) (different s a q h)) (sq_nonneg _))
  unfold room
  exact le_of_eq (by ring)

public theorem bound (s : c ∈ M) (a : ‖w‖=5) (p : x ∈ body c) (q : y ∈ body c)
    (e : 0 < δ) (r : dist x y ≤ δ) (k : 7 ≤ 2^m * δ) (J : Finset ℕ) :
    ∑ n ∈ J, ‖field c w n x-field c w n y‖ ≤ 4096*((m:ℝ)+1)*δ := by
  apply le_trans (Finset.sum_le_sum fun n _ ↦ pair s a.ge p q r n)
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [layer s a p e k J,layer s a q e k J]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
