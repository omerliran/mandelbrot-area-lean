module

public import MandelbrotArea.SurgeryRootFloorBlockCut
public import MandelbrotArea.OrbitPowerRestart
public import MandelbrotArea.LocalCubicNeighbor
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
# Reproducing a forward block at an earlier time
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

/-- At a point with a regular segment, every sufficiently close
pair of starting points has the same forward sum to any prescribed
relative tolerance. -/
public lemma forward_ratio (a : ∀ j ≤ m, mulAt c x j ≠ 0) (p : 27/4 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ y z : ℂ, dist y x ≤ r → dist z x ≤ r →
      (27/4)*from_point c y m ≤ B*from_point c z m := by
  have b : 0 < B := by linarith only [p]
  have t := from_point_pos c x m
  obtain ⟨w,u,v⟩ := exists_between (mul_lt_mul_of_pos_right p t)
  have e : ∀ᶠ y in 𝓝 x, (27/4)*from_point c y m < w ∧ w < B*from_point c y m :=
    (((from_point_continuous a).const_mul (27/4)).eventually (gt_mem_nhds u)).and
      (((from_point_continuous a).const_mul B).eventually (lt_mem_nhds v))
  obtain ⟨r,q,g⟩ := Metric.mem_nhds_iff.mp e
  exact ⟨r/2,half_pos q,fun _ _ i j ↦
    (g (mem_ball.mpr (i.trans_lt (half_lt_self q)))).1.le.trans
      (g (mem_ball.mpr (j.trans_lt (half_lt_self q)))).2.le⟩

public lemma copy_price (s : InfiniteReturns c) (y : Visits.Near c n n k)
    (f : (27/4)*from_point c (critical n c) m ≤ B*from_point c (critical k c) m) :
    block c n m ≤ B*block c k m := by
  have v := norm_pos_iff.mpr (s.nonzero n)
  have w := norm_pos_iff.mpr (s.nonzero k)
  rw [block_start,block_start,← div_eq_inv_mul,← div_eq_inv_mul,← mul_div_assoc,
    div_le_div_iff₀ v w]
  linarith only [mul_le_mul_of_nonneg_left
    (OrbitPower.nearest_derivative (no_short s _) y) (from_point_pos c (critical n c) m).le,
    mul_le_mul_of_nonneg_right f v.le]

public lemma small_copy (s : InfiniteReturns c) (a : AtSample c x m r)
    (e : dist (critical (n+1) c) x ≤ r/2)
    (v : 64*‖dyn c (n+1)‖ < r) (w : r ≤ 1)
    (g : ∀ y z : ℂ, dist y x ≤ r → dist z x ≤ r →
      (27/4)*from_point c y m ≤ B*from_point c z m) :
    ∃ j : ℕ, j+1+m ≤ n ∧ block c (n+1) m ≤ B*block c (j+1) m := by
  obtain ⟨k,y⟩ := nearest c (n+1) (Nat.succ_pos _)
  have l := y.1
  have p : 0 < k := by
    by_contra! z
    have d := OrbitPower.nearest_derivative (no_short s _) y
    rw [Nat.eq_zero_of_le_zero z] at d
    rw [show ‖dyn c 0‖ = 1 by simp [dyn,orbit]] at d
    linarith only [d,v,w]
  have G : dist (critical (n+1) c) c ≤ 4 := by
    rw [dist_eq_norm]
    have q : ‖c‖ ≤ 2 := critical_bound s.exceptional_mem.1 0
    linarith only [q,critical_bound s.exceptional_mem.1 (n+1),norm_sub_le (critical (n+1) c) c]
  have T : dist (critical k c) x ≤ r := by
    linarith only [(LocalCubic.neighbors (no_short s _) y).2.2,
      dist_triangle (critical k c) (critical (n+1) c) x,e,v,
      mul_le_mul_of_nonneg_left G (norm_nonneg (dyn c (n+1)))]
  have U : dist (critical (n+1) c) x ≤ r := by linarith only [e,dist_nonneg (x:=critical (n+1) c) (y:=x)]
  have V := a.gap T U l
  refine ⟨k-1,by omega,?_⟩
  rw [Nat.sub_add_cancel p]
  exact copy_price s y (g _ _ U T)

end
end MandelbrotArea.Periods.Surgery.RootFloor
