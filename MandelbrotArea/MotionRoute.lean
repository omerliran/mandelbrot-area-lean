module

public import MandelbrotArea.TerminalMotion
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
# A uniform path through a moving finite set of punctures

The number of segments and the clearance at the destination use
only the travel budget and the bounds on the terminal vertex.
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

@[expose] public def length (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pieces (m+i) + pieces (m+i) * length m i

public lemma scale_mono (l : m ≤ n) : scale m ≤ scale n :=
  pow_le_pow_right₀ (by norm_num) l

public structure EndPoint (S : Set (ℂ → ℂ)) (W : ℂ → ℂ) (b : ℂ) (R r D K : ℝ) : Prop where
  fin : S.Finite
  frame : Frame S b R
  ana : AnalyticOnNhd ℂ W (ball b R)
  one : 1 ≤ K
  bound : ∀ t ∈ closedBall b r, ‖W t‖ ≤ K
  open_bound : ∀ t ∈ closedBall b r, ∀ z ∈ ball t (safe D), ‖W z‖ ≤ 12*K^2
  clearance : ∀ t ∈ closedBall b r, ∀ Z ∈ S, Z ≠ 0 → 1/K ≤ dist (W t) (Z t)

namespace EndPoint
variable (h : EndPoint S W b R r D K)
include h

public lemma clean (v : a ∈ closedBall b r) (u : K ≤ scale m) :
    Clear S a m (W a) :=
  ⟨(h.bound _ v).trans u,fun Z k l ↦ (one_div_le_one_div_of_le
    (one_pos.trans_le h.one) u).trans (h.clearance _ v Z k l)⟩

public theorem route (d : Core b R r D L) (p : a ∈ closedBall b r)
    (y : W a = 0) (v : x ∈ closedBall b r) (k : K ≤ scale m) (e : K^3 ≤ m) :
    Route S x (m+count m L) (length m (count m L)) (W x) := by
  have j := h.clean p k
  rw [y] at j
  have u := one_pos.trans_le h.one
  apply travel (P:=fun i t ↦ Route S t (m+i) (length m i) (W t)) (convex_closedBall b r) p
    d.pos (by rw [y,length,Nat.add_zero]; exact Walk.nil _ j) _ v
    ((d.dist_le p v).trans (mul_le_mul_of_nonneg_left (count_spec m L) d.pos.le))
  intro i z f t b' w g
  have s : Hop S z t (m+i) D :=
    ⟨d.pos,w,h.frame.sub (d.sub f),h.frame.sub (d.sub b')⟩
  have l : K^3 ≤ ((m+i:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
  rw [length,← Nat.add_assoc]
  apply s.adjust g h.fin u (k.trans (scale_mono (Nat.le_add_right _ _))) (h.clearance _ f)
    (fun _ r l' ↦ s.src.terminal d.pos h.one l w (h.bound _ f) r l') _ h.one
  rw [dist_comm]
  exact terminal_slow d.pos (h.ana.mono (d.sub f)) (h.open_bound _ f) l w

end EndPoint

public theorem start_exists (K : ℝ) : ∃ m : ℕ, K ≤ scale m ∧ K^3 ≤ m := by
  obtain ⟨i,v⟩ := pow_unbounded_of_one_lt K (show 1 < (2:ℝ) by norm_num)
  obtain ⟨j,d⟩ := exists_nat_gt (K^3)
  exact ⟨i+j,(show K ≤ scale i from v.le).trans (scale_mono (Nat.le_add_right _ _)),
    d.le.trans (by exact_mod_cast (Nat.le_add_left j i))⟩

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
