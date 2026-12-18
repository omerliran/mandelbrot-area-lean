module

public import MandelbrotArea.ConstantGap
public import MandelbrotArea.PairCoverage
public import MandelbrotArea.RealPullback
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A period-independent exclusion at a canonical real center
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts

public lemma round_trip (w : Row c q) : RoundTrip c (q-1) := by
  have e : critical (q-1) (c:ℂ) = Q c q := by rw [crit_Q,Nat.sub_add_cancel w.pos]
  obtain ⟨g,k,b⟩ := w.inverse_uniform
  constructor
  · rw [e,Complex.norm_real,Real.norm_eq_abs]
    have v := abs_pos.mpr w.track.nonzero
    exact ⟨g,⟨by positivity,fun _ t ↦ (b _ t).2,fun _ t ↦ (b _ t).1⟩,k⟩
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  linarith only [w.derivative.2]

@[expose] public def vacant (w : Row c q) (D : ℝ) :=
  Schottky.clear (w.record.root:ℂ) (D * dist (c:ℂ) (w.record.root:ℂ)) (q-1)

/-- It suffices to test a constant multiple, independent of period and of the
return. The component in the conclusion may be a different one of that period. -/
public theorem real_fixed_estimate :
    ∃ D T : ℝ, 1 ≤ D ∧ 0 < T ∧
      ∀ {c : ℝ} {q : ℕ} (w : Row c q), vacant w D →
        period (closest c (q-1)) = q ∧ score c (closest c (q-1)) ≤ T := by
  obtain ⟨D,T,s,t,h⟩ := constant_gap
  refine ⟨D,T,s,t,?_⟩
  intro c q w f
  have p : critical (q-1) (w.record.root:ℂ) = 0 := by
    rw [crit_Q,Nat.sub_add_cancel w.pos,w.record.hit.vanishes,Complex.ofReal_zero]
  simpa only [Nat.sub_add_cancel w.pos] using
    h w.infinite.infinite.exceptional_mem.2 (round_trip w) p f

public theorem real_fixed_coverage :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {c : ℝ},
      (∃ᶠ q in atTop, ∃ w : Row c q, vacant w D) →
        (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨D,T,s,t,h⟩ := real_fixed_estimate
  refine ⟨D,s,?_⟩
  intro c v
  obtain ⟨_,w,_⟩ := v.exists
  refine ⟨w.infinite.infinite.exceptional_mem,Visits.infinite_scores t ?_⟩
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨q,⟨w,f⟩,y⟩ := (v.and_eventually m).exists
  obtain ⟨j,e⟩ := h w f
  exact (y _ e).ne j

public theorem real_fixed_obstruction :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {c : ℝ}, ¬Ample (c:ℂ) →
      ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t : ℂ,
        dist t (w.record.root:ℂ) < D * dist (c:ℂ) (w.record.root:ℂ) ∧
        ∃ i < q-1, critical i t = 0 := by
  obtain ⟨D,s,h⟩ := real_fixed_coverage
  refine ⟨D,s,?_⟩
  intro c y
  by_contra! v
  exact y (h (v.mono fun _ ⟨w,u⟩ ↦
    ⟨w,fun t b i l ↦ u t (mem_ball.mp b) i l⟩)).2

end
end MandelbrotArea.Rigidity.Segment
