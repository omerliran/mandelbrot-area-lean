module

public import MandelbrotArea.FaberPullAreaRoots
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniform area of the preimages carrying a full inverse disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Susceptibility (tree at_zero)
open Periods.Distortion (ball_area)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


@[expose] public def cloud (c : ℂ) (n : ℕ) (R : ℝ) :=
  ⋃ x ∈ roots c n R, ball x (80*R*rad c n R x)

public lemma cloud_finite (c : ℂ) (n : ℕ) (R : ℝ) : volume (cloud c n R) ≠ ⊤ := by
  unfold cloud
  have h := (roots c n R).finite_toSet
  finiteness

public lemma good_image (s : Small c R) (u : ‖(quad c)^[n] x‖ ≤ R^2) (h : Good c n x R) :
    x ∈ cloud c n R := by
  obtain ⟨g,d,b⟩ := h
  have p := s.pos
  have j : ‖(quad c)^[n] x‖ < R/4 := by nlinarith only [p,u,s.size]
  have t : Branch c n 0 (R/2) g := by
    apply d.trim
    intro z m
    rw [mem_ball]
    have q := dist_triangle z 0 ((quad c)^[n] x)
    rw [dist_zero_right,dist_zero_left] at q
    linarith only [q,mem_ball_zero_iff.mp m,j,p]
  have e : g 0 ∈ roots c n R :=
    root_iff.mpr ⟨t.right 0 (mem_ball_self (half_pos p)),g,t,rfl⟩
  refine mem_iUnion₂.mpr ⟨g 0,e,?_⟩
  have l : dist ((quad c)^[n] x) 0 < R/2/2 := by rw [dist_zero_right];linarith only [j]
  have k := forward_growth t.analytic t.inj l
  rw [b,dist_zero_right] at k
  rw [mem_ball,rad_eq p t]
  have q := t.positive (mem_ball_self (half_pos p))
  refine k.trans_lt ?_
  calc
    _ ≤ 4 * ‖deriv g 0‖ * R^2 := mul_le_mul_of_nonneg_left u (by positivity)
    _ < _ := by nlinarith only [mul_pos q (sq_pos_of_pos p)]

public theorem cloud_bound (a : c ∈ M) (n : ℕ) (p : 0 < R) (l : R ≤ 1) :
    volume.real (cloud c n R) ≤ 102400 * π * R^2 := by
  have d := measureReal_mono (μ:=volume) (root_union a n p l) measure_ball_ne_top
  rw [measureReal_biUnion_finset (packed c n p) (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_ne_top),ball_area _ (by norm_num)] at d
  refine (measureReal_biUnion_finset_le (roots c n R)
    (fun x ↦ ball x (80*R*rad c n R x))).trans ?_
  calc
    _ = (80*R)^2 * ∑ x ∈ roots c n R, volume.real (ball x (rad c n R x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have q := rad_nonneg p c n x
      rw [ball_area _ (by positivity),ball_area _ q,mul_pow,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans_eq (by ring)
end
end MandelbrotArea.Faber.Pull
