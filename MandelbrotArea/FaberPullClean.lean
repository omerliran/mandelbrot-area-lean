module

public import MandelbrotArea.FaberPullNarrow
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
# Full inverse disks at new minima and along orbits avoiding zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public theorem clear_at_zero (a : Regular c) (s : Small c R) (b : ‖(quad c)^[n] x‖ ≤ R)
    (l : ∀ i < n, R^2/4 < ‖(quad c)^[i] x‖) :
    Good c n x R := by
  rcases alternative c n x s.pos with h|h
  · exact h
  obtain ⟨j,i,v,u⟩ := narrow a s.pos b h
  exact ((l i (by omega)).not_ge (u.trans (s.control a j))).elim

public theorem record (a : Regular c) (s : Small c R) (b : ‖(quad c)^[n] x‖ = R^2)
    (l : ∀ i < n, ‖(quad c)^[n] x‖ ≤ ‖(quad c)^[i] x‖) : Good c n x R := by
  have t := s.pos
  have d := s.size
  refine clear_at_zero a s (by rw [b];nlinarith) fun i v ↦ ?_
  apply lt_of_lt_of_le _ (l i v)
  rw [b]
  nlinarith only [sq_pos_of_pos t]

public theorem clear (a : Regular c) (p : 0 < R)
    (l : ∀ i < n, 4 * Real.sqrt R * total c < ‖(quad c)^[i] x‖) :
    Good c n x R := by
  rcases alternative c n x p with h|⟨j,i,v,_,u⟩
  · exact h
  have b := (a.cost_le j).trans (mul_le_mul_of_nonneg_left (a.le_total j) (by norm_num))
  exact ((l i (by omega)).not_ge (u.trans
    ((mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)).trans_eq (by ring)))).elim

public lemma clear_radius (a : Regular c) (b : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ 4 * Real.sqrt R * total c < ε := by
  have h := a.total_pos
  let R := min 1 ((ε / (8*total c))^2)
  have p : 0 < R := by unfold R; positivity
  refine ⟨R,p,min_le_left _ _,?_⟩
  have q : Real.sqrt R ≤ ε / (8*total c) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩
  linarith only [b,(le_div_iff₀ (by positivity)).mp q]
end
end MandelbrotArea.Faber.Pull
