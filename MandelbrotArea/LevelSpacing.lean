module

public import MandelbrotArea.VisitDistortion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A lower spacing condition at true renormalization levels

The upper bound on returns follows inductively. For real parameters
the only additional conditions are the period ratios and a lower
bound on the first intermediate visits.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma Visits.mark_bound {W : Window} {s : ℂ} {m : ℕ} (v : Visits W s m) (k : ℕ) :
    ‖mark (W.param s) (W.q*(m+1)) k‖ ≤ 21/10 := by
  rw [mark,W.critical_visit,mul_left_comm,← mul_assoc,← W.V_original,norm_mul]
  exact (mul_le_mul_of_nonneg_left (v.reaches k) (norm_nonneg _)).trans v.scale

public lemma Window.Good.stays_of_marks {W : Window} {c : ℂ} (g : W.Good) (b : c ∈ W.box)
    (h : ∀ i, ‖mark c W.q i‖ ≤ 21/10) : 0 ∈ W.little c := by
  obtain ⟨s,k,rfl⟩ := b
  intro i
  cases i with
  | zero => simpa using W.zero_phase
  | succ i =>
    rw [W.critical_position]
    refine W.phase_iff.mpr ⟨_,?_,rfl⟩
    have w := h (i+1)
    rw [Window.position] at w
    nlinarith [(g.V0 (mem_closedBall_zero_iff.mp k)).1,norm_nonneg (W.Z s i)]

/-- Only the initial visits in each block are tested. -/
public structure Spaced (c : ℂ) (q m : ℕ → ℕ) : Prop where
  base : q 0 = 1
  next : ∀ j, q (j+1) = q j * (m j + 1)
  length : ∀ j, 64 ≤ m j
  lower : ∀ j i, i < m j → 17/20 ≤ ‖mark c (q j) (i+1)‖

namespace Spaced

variable {c : ℂ} {q m : ℕ → ℕ} (d : Spaced c q m)
include d

public lemma pos (j : ℕ) : 0 < q j := by
  induction j with
  | zero => rw [d.base]; norm_num
  | succ j ih => rw [d.next]; exact Nat.mul_pos ih (Nat.succ_pos _)

public lemma increasing : StrictMono q := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [d.next]
  exact lt_mul_of_one_lt_right (d.pos j) (by have := d.length j; omega)

public lemma band {W : Window} {s : ℂ} {j : ℕ} (e : c = W.param s) (p : W.q = q j)
    (g : W.Good) (b : ‖s‖ ≤ 3) (h : 0 ∈ W.little c) : Band c (q j) (m j) := by
  refine ⟨d.length j,fun i u ↦ ⟨d.lower j i u,?_⟩⟩
  rw [← p,e]
  rw [e] at h
  exact g.core_upper b h _

omit d in
public lemma start (p : c ∈ M) : c ∈ Window.unit.box ∧ 0 ∈ Window.unit.little c := by
  have t : ‖c‖ ≤ 2 := critical_bound p 0
  have b : c ∈ Window.unit.box :=
    ⟨c,mem_closedBall_zero_iff.mpr (t.trans (by norm_num)),by simp [Window.param,Window.unit]⟩
  refine ⟨b,Window.unit_good.stays_of_marks b (fun i ↦ ?_)⟩
  cases i with
  | zero => norm_num [mark]
  | succ i =>
    simpa [mark,Window.unit,dyn,orbit,zero_start] using
      ((critical_bound p i).trans (by norm_num : (2:ℝ) ≤ 21/10))

public theorem propagate (p : c ∈ M) (a : ∀ j, Aligned c (q j) (q (j+1))) (j : ℕ) :
    ∃ W : Window, W.q = q j ∧ W.Good ∧ c ∈ W.box ∧ 0 ∈ W.little c := by
  induction j with
  | zero => exact ⟨Window.unit,d.base.symm,Window.unit_good,start p⟩
  | succ j ih =>
    obtain ⟨W,k,g,b,h⟩ := ih
    obtain ⟨s,hs,e⟩ := b
    have u := mem_closedBall_zero_iff.mp hs
    have t := d.band e.symm k g u h
    have r := a j
    rw [d.next] at r
    rw [← k,← e] at t r
    rw [← e] at h
    have v : Visits W s (m j) := ⟨t.annulus g u,h,r⟩
    have b : W.param s ∈ W.box := ⟨s,hs,rfl⟩
    obtain ⟨Y,l⟩ := (t.check g b (v.next_mark.trans (by norm_num))).refine g b
    refine ⟨Y,by rw [l.periods,k,d.next],l.child,e ▸ l.contains,?_⟩
    rw [← e]
    exact l.child.stays_of_marks l.contains (by rw [l.periods]; exact v.mark_bound)

public theorem bands (p : c ∈ M) (a : ∀ j, Aligned c (q j) (q (j+1))) :
    Bands c q m := by
  refine ⟨d.base,d.next,fun j ↦ ?_⟩
  obtain ⟨W,k,g,⟨s,hs,e⟩,h⟩ := d.propagate p a j
  exact d.band e.symm k g (mem_closedBall_zero_iff.mp hs) h

public theorem coverage (p : c ∈ M) (a : ∀ j, Aligned c (q j) (q (j+1))) :
    c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c :=
  (d.bands p a).coverage

public lemma unbounded (l : ∀ j, HasLevel c (q (j+1))) : UnboundedLevels c := by
  refine frequently_atTop.mpr fun n ↦ ?_
  obtain ⟨i,h⟩ := (d.increasing.tendsto_atTop.eventually (eventually_ge_atTop n)).exists
  exact ⟨q (i+1),le_trans h (d.increasing (Nat.lt_succ_self _)).le,l i⟩

end Spaced

public theorem Spaced.real_bands {c : ℝ} {q m : ℕ → ℕ}
    (d : Spaced (c:ℂ) q m) (l : ∀ j, HasLevel (c:ℂ) (q (j+1))) : Bands (c:ℂ) q m := by
  have u := d.unbounded l
  exact d.bands u.infinite.exceptional_mem.1 fun j ↦ (l j).aligned u (d.pos _)

/-- Real renormalization with long separated returns. -/
public theorem real_spacing_coverage {c : ℝ} {q m : ℕ → ℕ}
    (d : Spaced (c:ℂ) q m) (l : ∀ j, HasLevel (c:ℂ) (q (j+1))) :
    (c:ℂ) ∈ exceptional ∧ PrimitiveInfinite (c:ℂ) ∧ Ample (c:ℂ) ∧
      ∃ U : ℕ → ↑components, Injective U ∧ ∀ j, period (U j) = q j ∧
        dist (c:ℂ) (central (U j)).val ^ 2 * π ≤ 40*volume.real (U j).val := by
  have r := d.real_bands l
  exact ⟨r.coverage.1,r.coverage.2.1,r.coverage.2.2,r.uniform⟩

end
end MandelbrotArea.Periods.Renorm
