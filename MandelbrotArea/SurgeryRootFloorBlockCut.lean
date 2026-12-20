module

public import MandelbrotArea.SurgeryRootFloorOrbitMoving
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

/-!
# Comparing complete segments of reciprocal derivatives
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

variable {N : ℕ → ℕ}

/-- Keep both the cutoff and the starting point explicit. -/
@[expose] public def block (c : ℂ) (i m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), ‖dyn c (j+i)‖⁻¹

public lemma block_start (c : ℂ) (i m : ℕ) :
    block c i m = ‖dyn c i‖⁻¹*from_point c (critical i c) m := by
  rw [block,from_point,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Visits.chain_rule (Nat.le_add_left i j),Nat.add_sub_cancel_right,norm_mul,
    mul_inv,mul_comm]

public lemma block_split (c : ℂ) (n m : ℕ) :
    weights c (n+1+m) = weights c n + block c (n+1) m := by
  rw [weights,weights,block,show n+1+m+1=n+1+(m+1) by omega,Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm i]

public lemma block_le (c : ℂ) (e : m+i ≤ n) : block c i m ≤ weights c n := by
  cases i with
  | zero => simpa [block,weights] using weights_mono c e
  | succ i =>
    have l : i+1+m ≤ n := by omega
    have d := weights_mono c l
    rw [block_split] at d
    linarith only [d,weights_pos c i]

public lemma from_point_continuous (h : ∀ j ≤ m, mulAt c x j ≠ 0) :
    ContinuousAt (fun z ↦ from_point c z m) x := by
  unfold from_point
  exact tendsto_finsetSum _ fun i t ↦ ((at_mul c i).tendsto x).norm.inv₀
    (norm_ne_zero_iff.mpr (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp t))))

public lemma critical_after (c : ℂ) (i j : ℕ) :
    critical (j+i) c = point c (critical i c) j := by
  rw [critical_eq,critical_eq,point,iterate_add_apply]

end
end MandelbrotArea.Periods.Surgery.RootFloor
