module

public import MandelbrotArea.Intrinsic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coverage determined entirely from orbit data

The block pattern is specified by elementary polynomial expressions
at the single parameter c, independent of its neighboring parameters.
It implies membership in any corresponding nested construction.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

/-- Lengths m determine successive periods q' = q(m+2). -/
@[expose] public def periods (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => periods b j * (b j+2)

public structure Pattern (b : ℕ → ℕ) (c : ℂ) : Prop where
  long : ∀ j, 64 ≤ b j
  test : ∀ j, Block c (periods b j) (b j)

namespace Nest

variable {T : Nest} {b : ℕ → ℕ}

public lemma periods_eq (base : T.W 0 = Window.unit) (h : ∀ j, (T.move j).m = b j) (i : ℕ) :
    (T.W i).q = periods b i := by
  induction i with
  | zero => rw [base]; rfl
  | succ i ih =>
    rw [← T.link,periods]
    change (T.W i).q*((T.move i).m+2) = _
    rw [ih,h]

public lemma contains {c : ℂ} (p : Pattern b c) (base : T.W 0 = Window.unit)
    (h : ∀ j, (T.move j).m = b j) : c ∈ T.set := by
  apply mem_iInter.mpr
  intro i
  induction i with
  | zero =>
    rw [base]
    refine ⟨c,mem_closedBall_zero_iff.mpr ?_,by simp [Window.unit,Window.param]⟩
    have z := (p.test 0).next
    simpa [periods,mark,dyn,orbit,quad] using (z.trans (by norm_num : (5:ℝ)/2 ≤ 3))
  | succ i ih =>
    have n := (p.test (i+1)).next
    rw [← periods_eq base h,← T.link] at n
    rw [← T.link]
    exact (T.move i).find_child ih (by rw [periods_eq base h,h]; exact p.test i) n

end Nest

public theorem Pattern.realizes {b : ℕ → ℕ} {c : ℂ} (p : Pattern b c) : Realizes b c := by
  obtain ⟨T,base,h⟩ := Nest.build Window.unit_good p.long
  exact ⟨T,base,h,Nest.contains p base h⟩

public theorem Pattern.unique {b : ℕ → ℕ} {c d : ℂ} (p : Pattern b c) (q : Pattern b d) : c = d := by
  obtain ⟨T,base,h⟩ := Nest.build Window.unit_good p.long
  exact Nest.unique (T := T) (Nest.contains p base h) (Nest.contains q base h)

public theorem Pattern.coverage {b : ℕ → ℕ} {c : ℂ} (p : Pattern b c) :
    c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c := p.realizes.properties

/-- Uniform constant, exact periods, and arbitrarily many different
components in the requested inequality. -/
public theorem Pattern.components {b : ℕ → ℕ} {c : ℂ} (p : Pattern b c) :
    ∃ C : ℕ → ↑components, Function.Injective C ∧ ∀ j, period (C j) = periods b j ∧
      dist c (central (C j)).val ^ 2 * π ≤ 40 * volume.real (C j).val := by
  obtain ⟨T,base,h,hc⟩ := p.realizes
  refine ⟨fun j ↦ (T.good j).component,
    fun _ _ e ↦ T.exact_periods.injective (congrArg period e),fun j ↦ ?_⟩
  rw [Window.Good.central_eq,Window.Good.period_eq,Nest.periods_eq base h]
  exact ⟨rfl,Nest.uniform_area hc j⟩

public theorem pattern_null : volume {c : ℂ | ∃ b, Pattern b c} = 0 := by
  refine measure_mono_null ?_ realizes_null
  rintro c ⟨b,p⟩
  exact ⟨b,p.realizes⟩

end
end MandelbrotArea.Periods.Renorm
