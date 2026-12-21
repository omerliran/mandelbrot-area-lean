module

public import MandelbrotArea.FaberPullAreaCloud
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
# Covering a visit by full inverse branches and earlier visits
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


/-- Points of the filled Julia set whose n-th image belongs to the closed disk of radius r. -/
@[expose] public def visitors (c : ℂ) (n : ℕ) (r : ℝ) :=
  {x ∈ body c | ‖(quad c)^[n] x‖ ≤ r}

public lemma body_ball (c : ℂ) : body c ⊆ ball (0:ℂ) 4 := by
  intro z h
  exact mem_ball_zero_iff.mpr ((show ‖z‖ ≤ 2 from h 0).trans_lt (by norm_num))

public lemma body_finite (c : ℂ) : volume (body c) ≠ ⊤ :=
  measure_ne_top_of_subset (body_ball c) measure_ball_ne_top

public lemma body_bound (c : ℂ) : volume.real (body c) ≤ 16 * π := by
  have h := measureReal_mono (μ:=volume) (body_ball c) measure_ball_ne_top
  rw [ball_area _ (by norm_num)] at h
  exact h.trans_eq (by ring)

public lemma visitors_small (c : ℂ) (n : ℕ) (r : ℝ) : visitors c n r ⊆ body c :=
  fun _ h ↦ h.1

@[expose] public def past (c : ℂ) (n : ℕ) (b : ℕ → ℝ) :=
  ⋃ j ∈ Finset.range n, visitors c (n-(j+1)) (b j)

public lemma past_subset (c : ℂ) (n : ℕ) (b : ℕ → ℝ) : past c n b ⊆ body c :=
  iUnion₂_subset fun _ _ ↦ visitors_small ..

public lemma past_finite (c : ℂ) (n : ℕ) (b : ℕ → ℝ) : volume (past c n b) ≠ ⊤ :=
  measure_ne_top_of_subset (past_subset ..) (body_finite c)

public lemma past_mem {b : ℕ → ℝ} (a : x ∈ body c) (d : n = i+1+j)
    (q : ‖(quad c)^[i] x‖ ≤ b j) : x ∈ past c n b := by
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),a,?_⟩
  rw [show n-(j+1) = i by omega]
  exact q

public lemma covered (a : Regular c) (s : Small c R) (n : ℕ) :
    visitors c n (R^2) ⊆ cloud c n R ∪ past c n (charge c R) := by
  rintro x ⟨v,k⟩
  rcases alternative c n x s.pos with h|h
  · exact Or.inl (good_image s k h)
  have p := s.pos
  have l : R^2 ≤ R := by nlinarith only [p,s.size]
  obtain ⟨j,i,d,q⟩ := narrow a s.pos (k.trans l) h
  exact Or.inr (past_mem v d q)
end
end MandelbrotArea.Faber.Pull
