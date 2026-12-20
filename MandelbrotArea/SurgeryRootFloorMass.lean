module

public import MandelbrotArea.SurgeryRootFloorFirstLarge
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
# Adding reciprocal derivatives across a common cut
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
variable {q : ℕ} {K : ℝ}

/-- The total absolute mass of the inverse derivatives at a
possibly displaced starting point. -/
@[expose] public def total (c x : ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ‖deriv ((quad c)^[i]) x‖⁻¹

public lemma Controlled.limit (h : Controlled c x n A) (s : c ∉ attracting)
    (p : 0 < A) : total c x n ≤ A * weights c n := by
  rw [total,weights,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i l
  have d : NoShort c i := fun _ _ m ↦ s (mem_iUnion.mpr ⟨_,m⟩)
  have a := h i (Nat.le_of_lt_succ (Finset.mem_range.mp l))
  have e := norm_pos_iff.mpr d.nonzero
  have v := pos_of_mul_pos_right (e.trans_le a) p.le
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ v e,one_mul]
  exact a

public lemma parts (c x : ℂ) (e : j+1+k = n) :
    total c x n = total c x j +
      (2*‖(quad c)^[j] x‖*‖deriv ((quad c)^[j]) x‖)⁻¹ *
      total c ((quad c)^[j+1] x) k := by
  unfold total
  rw [← e,show j+1+k+1 = j+1+(k+1) by omega,Finset.sum_range_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LastDisk.chain c x (show j+1+i = j+1+i from rfl),mul_inv_rev]

public lemma combine (s : c ∉ attracting) (e : j+1+k = n) (t : 2 ≤ A)
    (u : Controlled c x j A)
    (g : 4 ≤ 2*‖(quad c)^[j] x‖*‖deriv ((quad c)^[j]) x‖)
    (l : total c ((quad c)^[j+1] x) k ≤ 2*A*weights c k) :
    total c x n ≤ 2*A*weights c n := by
  have p : 0 < A := by linarith only [t]
  have P := (u.limit s p).trans (mul_le_mul_of_nonneg_left
    (weights_mono c (show j ≤ n by omega)) p.le)
  have Q := l.trans (mul_le_mul_of_nonneg_left (weights_mono c
    (show k ≤ n by omega)) (by positivity : 0 ≤ 2*A))
  have V := (inv_le_inv₀ (by linarith only [g]) (by norm_num : (0:ℝ) < 4)).mpr g
  rw [parts c x e]
  have J : 0 ≤ total c ((quad c)^[j+1] x) k :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  linarith only [P,Q,mul_le_mul_of_nonneg_right V J,J]

end
end MandelbrotArea.Periods.Surgery.RootFloor
