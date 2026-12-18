module

public import MandelbrotArea.MotionStep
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
# A relative displacement estimate for pairs of marked points

Normalize at the larger of the two moduli. Both the normalization
factor and the normalized difference have a small relative change.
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

public structure Frame (S : Set (ℂ → ℂ)) (b : ℂ) (R : ℝ) : Prop where
  zero : 0 ∈ S
  one : 1 ∈ S
  ana : ∀ Y ∈ S, AnalyticOnNhd ℂ Y (ball b R)
  fixed : ∀ t ∈ ball b R, InjOn (fun Y ↦ Y t) S

public lemma Frame.sub (h : Frame S b R) (s : ball a D ⊆ ball b R) :
    Frame S a D :=
  ⟨h.zero,h.one,fun _ k ↦ (h.ana _ k).mono s,fun _ u ↦ h.fixed _ (s u)⟩

namespace Frame
variable (h : Frame S b R)
include h

public lemma distinct (y : Y ∈ S) (z : Z ∈ S) (d : Y ≠ Z) (t) (u : t ∈ ball b R) :
    Y t ≠ Z t := fun e ↦ d (h.fixed t u y z e)

public lemma omits (y : Y ∈ S) (d : Y ≠ 0) (e : Y ≠ 1) : Omits Y b R :=
  ⟨h.ana _ y,h.distinct y h.zero d,h.distinct y h.one e⟩

public lemma move (p : 0 < R) (w : dist x b ≤ R*step m)
    (y : Y ∈ S) (l : 1 ≤ 10000*scale m^2 * ‖Y b‖)
    (u : ‖Y b‖ ≤ 10000*scale m^2) :
    100000*‖Y x-Y b‖ ≤ ‖Y b‖ := by
  by_cases t : Y = 1
  · simp [t]
  have d : Y ≠ 0 := by intro k; norm_num [k] at l
  exact relative_small p w (h.omits y d t) l u

public lemma ratio (y : Y ∈ S) (z : Z ∈ S) (d : Y ≠ 0) (e : Z ≠ 0) (u : Y ≠ Z) :
    Omits (fun t ↦ (Y t-Z t)/Y t) b R := by
  have m := h.distinct y h.zero d
  refine ⟨fun t v ↦ ((h.ana Y y t v).sub (h.ana Z z t v)).div (h.ana _ y t v) (m t v),
    fun t v ↦ div_ne_zero (sub_ne_zero.mpr (h.distinct y z u t v)) (m t v),?_⟩
  intro t v f
  have q : Y t-Z t = Y t := (div_eq_one_iff_eq (m t v)).mp f
  exact h.distinct z h.zero e t v (sub_eq_self.mp q)

end Frame

public lemma multiply {u v w t : ℂ} (d : 100000*‖v-u‖ ≤ ‖u‖)
    (e : 100000*‖t-w‖ ≤ ‖w‖) :
    10000*‖t*v-w*u‖ ≤ ‖w*u‖ := by
  have k : ‖v‖ ≤ 2*‖u‖ := by linarith only [d,norm_sub_norm_le v u,norm_nonneg u]
  rw [show t*v-w*u=(t-w)*v+w*(v-u) by ring,norm_mul w u]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
  rw [norm_mul,norm_mul]
  linarith only [mul_le_mul e k (norm_nonneg _) (norm_nonneg _),
    mul_le_mul_of_nonneg_left d (norm_nonneg w),mul_nonneg (norm_nonneg w) (norm_nonneg u)]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
