module

public import MandelbrotArea.PeerQuotient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
An earlier mark of smallest modulus supplies a normalized displacement.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

public structure Motion (a : ℂ) (R : ℝ) (n j : ℕ) (g : ℂ → ℂ) (L : ℝ) : Prop where
  pos : 0 < R
  free : clear a R n
  pull : Pull a R n g
  base : g a = a
  short : NoShort a n
  index : j < n
  least : ∀ i < n, ‖critical j a‖ ≤ ‖critical i a‖
  value : ‖critical j a‖ * ‖dyn a n‖ = Real.exp L
  large : 64 ≤ L

@[expose] public def mark (g : ℂ → ℂ) (j : ℕ) := Rigidity.point g (j+1)

@[expose] public def shift (g : ℂ → ℂ) (j : ℕ) := Graphs.relative id g (mark g j)

namespace Motion
variable (s : Motion a R n j g L)
include s

public lemma first : FirstHit a n := by
  refine ⟨?_,s.free a (mem_ball_self s.pos)⟩
  rw [critical_eq]
  exact (congrArg ((quad a)^[n]) s.base.symm).trans (s.pull.ends a (mem_ball_self s.pos))

public lemma offset (i : ℕ) : dist a (mark g i a) = ‖critical i a‖^2 := by
  rw [mark,Rigidity.meet s.base,return_offset]

public lemma companion : ∃ i < n, mark g i a ≠ mark g j a ∧
    |Real.log (dist a (mark g j a) / dist (mark g j a) (mark g i a))| ≤
      Real.log (1+65536*(Real.exp L)^2) := by
  let A := ‖critical j a‖
  let B := 256*A^2*‖dyn a n‖
  have d := s.first
  have l := s.index
  have p : 0 < A := norm_pos_iff.mpr (d.earlier _ l)
  have r : 4 ≤ A*‖dyn a n‖ := le_trans (by linarith only [Real.add_one_le_exp L,s.large]) s.value.ge
  have q : 4*A ≤ B := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left r p.le,p]
  have v : ∃ i < n, i ≠ j ∧ ‖critical i a‖ ≤ B := by
    by_cases h : 2*(j+1) = n+1
    · by_contra! y
      have e : A*‖dyn a n‖ ≤ 9/4 := d.mid_bound l h y
      linarith only [e,r]
    exact d.second s.short l h
  obtain ⟨i,m,u,k⟩ := d.choose_mark s.short l q v
  have e := dist_triangle (critical (j+1) a) a (critical (i+1) a)
  rw [dist_comm _ a,return_offset,return_offset] at e
  refine ⟨i,m,?_,?_⟩
  · rw [mark,mark,Rigidity.meet s.base,Rigidity.meet s.base]
    intro y; norm_num [y] at k
  rw [s.offset,mark,mark,Rigidity.meet s.base,Rigidity.meet s.base,← s.value]
  exact price_log p k (e.trans (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) u 2) _))

public lemma apart (w : i < n) : ∀ z ∈ ball a R, g z ≠ mark g i z :=
  marks_apart s.free s.pull (Nat.succ_pos i) w

public lemma marked (w : i < n) : Pull a R (n-(i+1)) (mark g i) :=
  Rigidity.marks s.pull w

public lemma bounded (v : x ∈ ball a (safe R)) : ‖shift g j x‖ ≤ Real.exp L := by
  obtain ⟨i,m,p,y⟩ := s.companion
  exact relative_bound s.large s.pos s.pull.ana s.base (s.marked s.index).ana
    (s.marked m).ana ((s.marked m).distinct (s.marked s.index) s.free
      (Nat.sub_le _ _) (Nat.sub_le _ _) s.pos p)
    (fun z w ↦ (other s.free s.pull (Nat.succ_pos j) s.index z w).symm)
    (fun z w ↦ (other s.free s.pull (Nat.succ_pos i) m z w).symm)
    (s.apart s.index) (s.apart m) y v

public lemma analytic : AnalyticOnNhd ℂ (shift g j) (ball a R) :=
  fun z w ↦ (analyticAt_id.sub (s.pull.ana z w)).div
    (((s.marked s.index).ana z w).sub (s.pull.ana z w))
    (sub_ne_zero.mpr (s.apart s.index z w).symm)

end Motion

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
