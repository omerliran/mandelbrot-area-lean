module

public import MandelbrotArea.WindowTransferCount
public import MandelbrotArea.WindowTransferTest
public import MandelbrotArea.WindowTransferCollide
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Center existence from a finite sequence of itinerary windows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

namespace Window
variable (u : Window m n c D L δ)
include u

/-- If any marked difference crosses its half-bound, the same open
window already contains an exact-period center. There is no need to
know an upper bound on the count in order to locate this first zero. -/
public theorem center (d : 0 < δ) (p : i < n) (q : i*2 ≤ n)
    (v : x ∈ D) (s : ‖(mark m n).eval x - (mark m i).eval x‖ < δ/2) :
    ∃ a ∈ D, critical m a = 0 := by
  obtain ⟨h,t⟩ := u.count p q
  have e (y : ℂ) (r : y ∈ frontier D) :
      δ ≤ ‖(mark m n - mark m i).eval y‖ := by
    rw [eval_sub]; exact u.last i p y r
  obtain ⟨z,b,_⟩ := small_factor (f := fun _ => 0) u.op u.bd h d e
    analyticOnNhd_const (fun _ _ => mem_ball_self one_pos) le_rfl v (by rw [eval_sub];exact s)
  have a := Multiset.card_pos_iff_exists_mem.mpr ⟨z,b⟩
  rw [t] at a
  have w : 0 < (inside D (mark m 1)).card := Nat.pos_of_ne_zero fun k => by
    rw [k,mul_zero] at a
    exact (lt_irrefl _ a)
  obtain ⟨y,r⟩ := Multiset.card_pos_iff_exists_mem.mp w
  obtain ⟨l,f⟩ := (inside_mem (mark_succ_ne m 0)).mp r
  exact ⟨y,l,(u.marked y l).zero.mp f⟩

end Window

/-- Only a finite list of windows is needed, with inclusion toward the
longer itineraries. The return period is m+1. -/
public structure Run (m : ℕ) (c : ℂ) (W : ℕ → Set ℂ) (L δ : ℝ) (k N : ℕ) : Prop where
  good : ∀ j, k ≤ j → j ≤ N → Window m j c (W j) L δ
  nested : ∀ i j, k ≤ i → i ≤ j → j ≤ N → W j ⊆ W i

variable {W : ℕ → Set ℂ}

namespace Run

public lemma restrict (r : Run m c W L δ k N)
    (a : k ≤ i) (b : j ≤ N) : Run m c W L δ i j :=
  ⟨fun s u v => r.good s (a.trans u) (v.trans b),
    fun s t u v w => r.nested s t (a.trans u) v (w.trans b)⟩

/-- A fixed finite depth forces at least one center in the initial
window. The constants are independent of the return period. -/
public theorem locate (l : 0 < L) (d : 0 < δ) (k : ℕ) :
    ∃ N : ℕ, k ≤ N ∧ ∀ {m : ℕ} {c : ℂ} {W : ℕ → Set ℂ},
      Run m c W L δ k N → ∃ a ∈ W k, critical m a = 0 := by
  obtain ⟨M,b,h⟩ := collision l d k
  refine ⟨M,b,fun {m c W} r => ?_⟩
  have g := r.good M b le_rfl
  obtain ⟨n,i,s,t,v,w,f⟩ := h (fun j => (mark m j).eval c) (g.bounded c g.mem)
  have u := r.good n s t
  obtain ⟨a,y,e⟩ := u.center d v w u.mem f
  exact ⟨a,r.nested k n le_rfl s t y,e⟩

end Run

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
