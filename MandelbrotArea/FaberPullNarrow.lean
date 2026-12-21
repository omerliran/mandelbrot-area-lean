module

public import MandelbrotArea.FaberPullRegular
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
# A contracting estimate for obstructions near the critical point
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


/-- Size assigned to a prior visit if the terminal point is close to zero. -/
@[expose] public def charge (c : ℂ) (R : ℝ) (j : ℕ) :=
  (9 * Real.sqrt R * R^2) * weight c j

public lemma Regular.charge_pos (a : Regular c) (p : 0 < R) (j : ℕ) : 0 < charge c R j :=
  mul_pos (by positivity) (a.weight_pos j)

public lemma Regular.charge_sum (a : Regular c) (R : ℝ) :
    HasSum (charge c R) (9 * Real.sqrt R * R^2 * total c) :=
  a.sum.hasSum.mul_left _

public theorem narrow (a : Regular c) (p : 0 < R) (b : ‖(quad c)^[n] x‖ ≤ R)
    (h : Hit c n x R) :
    ∃ j i : ℕ, n = i + 1 + j ∧ ‖(quad c)^[i] x‖ ≤ charge c R j := by
  obtain ⟨j,i,g,e,l⟩ := h
  have q : ‖critical j c‖ ≤ 3 * R := by
    have d := dist_triangle (critical j c) ((quad c)^[n] x) 0
    rw [dist_zero_right,dist_zero_right] at d
    linarith only [d,b,e]
  refine ⟨j,i,g,l.trans ?_⟩
  rw [a.cost_eq j,charge]
  calc
    _ ≤ Real.sqrt R * ((3 * R)^2 * weight c j) := by
      have t := a.weight_pos j
      gcongr
    _ = _ := by ring

public structure Small (c : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  size : R ≤ 1/64
  mass : 9 * Real.sqrt R * total c ≤ 1/4

public lemma Regular.small (a : Regular c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 0 < R → R ≤ δ → Small c R := by
  have p := a.total_pos
  refine ⟨min (1/64) ((1/(36*total c))^2),by positivity,fun R h m ↦
    ⟨h,(le_min_iff.mp m).1,?_⟩⟩
  have q := (Real.sqrt_le_iff).mpr ⟨by positivity,(le_min_iff.mp m).2⟩
  have d := (le_div_iff₀ (by positivity)).mp q
  linarith only [d]

public lemma Small.budget (b : Small c R) :
    9 * Real.sqrt R * R^2 * total c ≤ R^2/4 := by
  linarith only [mul_le_mul_of_nonneg_right b.mass (sq_nonneg R)]

public lemma Small.control (b : Small c R) (a : Regular c) (j : ℕ) :
    charge c R j ≤ R^2/4 :=
  (mul_le_mul_of_nonneg_left (a.le_total j) (by positivity :
    0 ≤ 9 * Real.sqrt R * R^2)).trans b.budget
end
end MandelbrotArea.Faber.Pull
