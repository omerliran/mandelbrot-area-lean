module

public import MandelbrotArea.RunTransfer
public import MandelbrotArea.Renormalizations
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
# A finite critical orbit certificate yields a refinement

No center, area, parameter disk or restriction of the next period
is supplied to the construction.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace BlockData

variable {W : Window} {s c : ℂ} {q m : ℕ}

public lemma Positions.upper (h : Positions (W.param s) W.q m)
    (g : W.Good) (hs : ‖s‖ ≤ 3) {i : ℕ} (hi : i < m) :
    ‖W.Z s i‖ ≤ 13/5 := by
  have k := h.bounded _ hi
  rw [Window.position] at k
  nlinarith [(g.V0 hs).1,norm_nonneg (W.Z s i)]

public lemma Positions.active_window (h : Positions (W.param s) W.q m)
    (g : W.Good) (hs : ‖s‖ ≤ 3) {i : ℕ} (hi : i ≤ m) :
    W.V s i ≠ 0 := by
  apply norm_pos_iff.mp
  rw [← g.factors hs]
  exact mul_pos (h.active _ hi) (g.vpos hs)

public lemma Check.moves (h : Check (W.param s) W.q m) : W.U s m ≠ 0 := by
  rw [Window.U_original]
  exact div_ne_zero (mul_ne_zero h.simple W.tp) W.rp

@[expose] public def Check.run (h : Check (W.param s) W.q m) (g : W.Good) (hs : ‖s‖ ≤ 3) : Run W where
  s := s
  m := m
  pos := h.pos
  good := g
  inside := hs
  bounded := fun _ hi ↦ h.upper g hs hi
  last := by rw [← W.final_mark]; exact h.last
  active := fun _ hi ↦ h.active_window g hs hi
  moves := h.moves

public lemma Check.pass (h : Check (W.param s) W.q m) (g : W.Good) (hs : ‖s‖ ≤ 3) :
    (h.run g hs).Admissible := by
  refine ⟨(h.run g hs).load_compare.trans ?_,fun i hi ↦ (h.run g hs).separation i (h.apart i hi)⟩
  exact (mul_le_mul_of_nonneg_left h.bound (by norm_num : (0:ℝ) ≤ 8)).trans (by norm_num)

public theorem Check.refine (h : Check c W.q m) (g : W.Good) (b : c ∈ W.box) :
    ∃ Y, Refinement c W Y m := by
  obtain ⟨s,k,rfl⟩ := b
  exact (h.pass g (mem_closedBall_zero_iff.mp k)).refine_window

end BlockData

namespace Refinement

variable {c : ℂ} {W Y : Window} {m : ℕ} (h : Refinement c W Y m)
include h

public lemma dvd : W.q ∣ Y.q := ⟨_,h.periods⟩

public lemma step : W.q < Y.q := by
  rw [h.periods]
  exact lt_mul_of_one_lt_right W.qp (Nat.succ_lt_succ h.positive)

public lemma little : Y.little c ⊆ W.little c := by
  intro y hy i
  have p : i = i%(m+1)+(m+1)*(i/(m+1)) := (Nat.mod_add_div _ _).symm
  change (quad c)^[W.q*i] y ∈ W.phase
  rw [p,Nat.mul_add,← Nat.mul_assoc,iterate_add_apply,← h.periods]
  exact h.control _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) (hy _)

public lemma divide {i : ℕ} (l : i < Y.q) :
    ∃ j k : ℕ, j < W.q ∧ k ≤ m ∧ i = j+W.q*k := by
  rw [h.periods,mul_comm] at l
  exact ⟨i%W.q,i/W.q,Nat.mod_lt _ W.qp,Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul W.qp).mpr l),
    (Nat.mod_add_div _ _).symm⟩

end Refinement

end
end MandelbrotArea.Periods.Renorm
