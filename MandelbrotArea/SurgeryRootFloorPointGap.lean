module

public import MandelbrotArea.SurgeryRootFloorPointSample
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
# Disjoint copies of any finite forward orbit segment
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

/-- Every finite orbit segment beginning at a point of the
postcritical closure is sampled on disjoint time intervals. -/
public theorem at_sample (s : InfiniteReturns c) (a : x ∈ orbitSet c) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ AtSample c x m r := by

  have step (j : ℕ) : ∀ᶠ y in 𝓝 x, 0 < j → dist (point c x j) x/2 < dist (point c y j) x := by
    by_cases v : 0 < j
    · have q := dist_pos.mpr (no_periodic s a v)
      have F : Continuous (fun y ↦ dist (point c y j) x) :=
        (cont_point c j).dist continuous_const
      exact (F.continuousAt.eventually (lt_mem_nhds (half_lt_self q))).mono fun _ l _ ↦ l
    exact Eventually.of_forall fun _ l ↦ (v l).elim
  have near (j : ℕ) : ∀ᶠ y in 𝓝 x, 0 < j → dist y x < dist (point c x j) x/2 := by
    by_cases v : 0 < j
    · filter_upwards [ball_mem_nhds x (half_pos (dist_pos.mpr (no_periodic s a v)))] with y u _
      exact mem_ball.mp u
    exact Eventually.of_forall fun _ l ↦ (v l).elim
  have e := (Finset.eventually_all (Finset.range (m+1))).mpr
    (fun j _ ↦ (step j).and ((near j).and (weight_copy s x j)))
  obtain ⟨r,p,H⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨r/2,half_pos p,?_,?_⟩
  · intro i j u v t
    by_contra! g
    have l : 0 < j-i := by omega
    have h : j-i ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
    have F := (H (mem_ball.mpr (u.trans_lt (half_lt_self p))) _ h).1 l
    have G := (H (mem_ball.mpr (v.trans_lt (half_lt_self p))) _ h).2.1 l
    change _ < dist ((quad c)^[j-i] (critical i c)) x at F
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel t.le,← critical_eq] at F
    exact F.not_ge G.le
  intro i u
  rw [from_point,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j v ↦
    (H (mem_ball.mpr (u.trans_lt (half_lt_self p))) _ v).2.2 i rfl

end
end MandelbrotArea.Periods.Surgery.RootFloor
