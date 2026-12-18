module

public import MandelbrotArea.LinearChains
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Counting the steps used to cross each annulus

The first index crossing radius r is compared with the first index
crossing r/2. There is at most a factor 9/8 overshoot in one step.
A quick crossing therefore contains a step comparable to r.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

@[expose] public def rad (R : ℝ) (k : ℕ) := R*(1/2)^(k+1)

public lemma positive (p : 0 < R) (k : ℕ) : 0 < rad R k := by unfold rad; positivity

public lemma half (R : ℝ) (k : ℕ) : rad R (k+1) = rad R k/2 := by
  unfold rad
  rw [pow_succ]
  ring

public lemma smaller (p : 0 < R) (h : i ≤ j) : rad R j ≤ rad R i :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ h)) p.le

public lemma small_rad (p : 0 < R) (k : ℕ) : 2 * rad R k ≤ R := by
  have h := smaller p (Nat.zero_le k)
  have y : rad R 0 = R/2 := by unfold rad; norm_num; ring
  rw [y] at h
  linarith

public structure Track (c p : ℂ) (R : ℝ) (N n : ℕ) (w : ℕ → ℂ) : Prop where
  pos : 0 < R
  pin : p ∈ body c
  steps : ∀ i < n, Step c (w i) (w (i+1))
  near : dist (w 0) p ≤ rad R N
  out : R ≤ dist (w n) p

namespace Track
variable (s : Track c p R N n w)
include s

public lemma path (i : ℕ) : ∃ j, rad R i ≤ dist (w j) p :=
  ⟨n,(by linarith [s.out,positive s.pos i,small_rad s.pos i])⟩

open Classical in
@[expose] public noncomputable def time (s : Track c p R N n w) (i : ℕ) :=
  Nat.find (s.path i)

public lemma le (k : ℕ) : s.time k ≤ n := by
  classical
  exact Nat.find_min' (s.path k) (by linarith [s.out,positive s.pos k,small_rad s.pos k])

public lemma lower (i) : rad R i ≤ dist (w (s.time i)) p := by
  classical
  exact Nat.find_spec (s.path i)

public lemma before (t : i < s.time k) : dist (w i) p < rad R k := by
  classical
  exact lt_of_not_ge (Nat.find_min (s.path k) t)

public lemma anti (l : k ≤ j) : s.time j ≤ s.time k := by
  classical
  exact Nat.find_min' (s.path j) ((smaller s.pos l).trans (s.lower k))

public lemma over (l : k ≤ N) : 8*dist (w (s.time k)) p ≤ 9*rad R k := by
  cases h : s.time k with
  | zero => linarith [s.near,smaller s.pos l,positive s.pos k]
  | succ i =>
    have d : i < s.time k := by omega
    have f := s.steps i (d.trans_le (s.le k)) p s.pin
    linarith [s.before d,dist_comm p (w i),dist_triangle (w (i+1)) (w i) p]

public lemma long_step (l : k < N) (b : 0 < L) (u : s.time k - s.time (k+1) ≤ L) :
    ∃ i, i < s.time k ∧ rad R k/(4*L) ≤ dist (w (i+1)) (w i) := by
  let d := rad R k/(4*L)
  have H := positive s.pos k
  have D : 0 < d := by unfold d; positivity
  by_contra! y
  let a := s.time (k+1)
  have t : a ≤ s.time k := s.anti (Nat.le_succ k)
  have j (i : ℕ) (p' : i+a ≤ s.time k) :
      dist (w (i+a)) p ≤ dist (w a) p + (i:ℝ)*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,Nat.cast_succ]
      have f : dist (w (i+a+1)) (w (i+a)) < d := y _ (by omega)
      linarith [ih (by omega),dist_triangle (w (i+a+1)) (w (i+a)) p]
  have m := j (s.time k-a) (by omega)
  rw [Nat.sub_add_cancel t] at m
  have v := mul_le_mul_of_nonneg_right (show ((s.time k-a:ℕ):ℝ) ≤ L by exact_mod_cast u) D.le
  have f : (L:ℝ)*d = rad R k/4 := by unfold d; field_simp
  have r : 8 * dist (w a) p ≤ 9 * rad R (k+1) := s.over l
  rw [half] at r
  linarith [s.lower k]

end Track

end
end MandelbrotArea.Periods.Renorm.Separation
