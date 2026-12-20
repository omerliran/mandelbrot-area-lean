module

public import MandelbrotArea.SurgeryRootFloorPointComplete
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
# Summable forward orbits at every concentration point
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

public lemma heavy_mem (s : InfiniteReturns c) (h : ¬Light c x) : x ∈ orbitSet c := by
  by_contra t
  obtain ⟨r,b,f⟩ := isOpen_iff.mp (orbitSet_compact s).isClosed.isOpen_compl x t
  apply h
  intro ε p
  refine ⟨r/2,half_pos b,Eventually.of_forall fun n I a ↦ ?_⟩
  have g : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i u ↦
    f (mem_ball.mpr ((a _ u).2.trans_lt (half_lt_self b))) (critical_in_orbit c i)
  rw [g,Finset.sum_empty]
  exact (mul_pos p (weights_pos _ _)).le

public lemma heavy_regular (s : InfiniteReturns c) (h : ¬Light c x) (i : ℕ) :
    mulAt c x i ≠ 0 :=
  Punctures.unramified (fun _ _ e ↦ h (orbit_relation s (j:=0) e))

/-- Any atom of the normalized reciprocal masses must have a
summable forward orbit. This includes atoms formed at the cutoff. -/
public theorem heavy_summable (s : InfiniteReturns c) (h : ¬Light c x) :
    Summable (fun j ↦ ‖mulAt c x j‖⁻¹) := by
  by_contra t
  apply h
  intro ε e
  obtain ⟨m,v⟩ : ∃ m, 19/ε < from_point c x m := by
    by_contra! f
    apply t
    apply summable_of_sum_range_le (c:=19/ε) (fun j ↦ by positivity)
    rintro (_|m)
    · rw [Finset.range_zero,Finset.sum_empty]
      positivity
    exact f m
  obtain ⟨R,p,H⟩ := at_sample s (heavy_mem s h) m
  let r := min R 1
  have w : 0 < r := lt_min p one_pos
  refine ⟨r/2,half_pos w,?_⟩
  filter_upwards [(divergent s).eventually
    (eventually_ge_atTop (64/r*from_point c x m))] with n b I a
  have j := (H.shrink (min_le_left R 1)).complete s w (min_le_right _ _) a
  apply le_of_mul_le_mul_right _ (lt_trans (by positivity) v)
  linarith only [b,j,mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp v) (weights_pos c n)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
