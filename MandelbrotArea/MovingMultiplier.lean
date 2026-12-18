module

public import MandelbrotArea.SatelliteChain
public import MandelbrotArea.Neutral
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping

/-!
# A nonconstant analytic curve of periodic points has varying neutral multiplier

Otherwise the parameter projection maps a neighborhood into the
neutral locus, which has area zero. Constancy of the parameter would
then force a single polynomial iterate to agree with the identity
on an open set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {q : ℕ} {p c z : ℂ} {T : ℂ → ℂ × ℂ}

public structure Moving (q : ℕ) (T : ℂ → ℂ × ℂ) (z : ℂ) : Prop where
  pos : 0 < q
  analytic : AnalyticAt ℂ T z
  varies : ¬ ∀ᶠ u in 𝓝 z, T u = T z
  period : ∀ᶠ u in 𝓝 z, move q (T u) = (T u).2

public lemma no_fixed_germ (a : c ∈ M) (n : 0 < q) :
    ¬ ∀ᶠ y in 𝓝 p, point c y q = y := by
  intro h
  have an : AnalyticOnNhd ℂ ((quad c)^[q]) univ :=
    fun z _ ↦ (an_move q (c,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have t := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_univ
    (mem_univ p) (show (quad c)^[q] =ᶠ[𝓝 p] id from h)
  have u := bounded a n (show IsPeriodicPt (quad c) q 3 from t (mem_univ 3))
  norm_num at u

namespace Moving

variable (h : Moving q T z)
include h

public theorem varies_parameter (a : (T z).1 ∈ M) :
    𝓝 (T z).1 ≤ Filter.map (proj T) (𝓝 z) := by
  have an : AnalyticAt ℂ (proj T) z := analyticAt_fst.comp h.analytic
  refine an.eventually_constant_or_nhds_le_map_nhds.resolve_left (fun s ↦ ?_)
  have v := (analyticAt_snd.comp h.analytic).eventually_constant_or_nhds_le_map_nhds
  rcases v with y|y
  · exact h.varies ((s.and y).mono fun _ e ↦ Prod.ext e.1 e.2)
  apply no_fixed_germ (p:=(T z).2) a h.pos
  apply y
  rw [mem_map]
  filter_upwards [s,h.period] with u w l
  change point (T z).1 (T u).2 q = (T u).2
  rw [← show (T u).1 = (T z).1 from w]
  exact l

public theorem varies_weight (a : (T z).1 ∈ M) (t : ‖weight q (T z)‖ = 1) :
    𝓝 (weight q (T z)) ≤ map (weight q ∘ T) (𝓝 z) := by
  have an := (an_weight q (T z)).comp h.analytic
  refine an.eventually_constant_or_nhds_le_map_nhds.resolve_left (fun s ↦ ?_)
  have v : neutral ∈ 𝓝 (T z).1 := by
    apply h.varies_parameter a
    rw [mem_map]
    filter_upwards [s,h.period] with u w l
    apply mem_iUnion.mpr
    refine ⟨q-1,(T u).2,?_⟩
    rw [Nat.sub_add_cancel h.pos]
    exact ⟨(state _ _ _).1.trans l,(congrArg norm w).trans t⟩
  obtain ⟨r,p,m⟩ := Metric.mem_nhds_iff.mp v
  exact (isOpen_ball.measure_pos volume (nonempty_ball.mpr p)).not_ge
    ((measure_mono m).trans_eq neutral_null)

public lemma frequent (a : (T z).1 ∈ M) (t : ‖weight q (T z)‖ = 1) :
    ∃ᶠ u in 𝓝 z, ‖weight q (T u)‖ < 1 := by
  have v : weight q (T z) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr t.le
  have r := (mem_closure_iff_frequently.mp v).filter_mono (h.varies_weight a t)
  rw [frequently_map] at r
  exact r.mono fun _ e ↦ mem_ball_zero_iff.mp e

end Moving

end NeutralCycle

end
end MandelbrotArea.Periods
