module

public import MandelbrotArea.ChosenRoute
public import MandelbrotArea.ShortMinimum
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
# A small logarithmic value forces the fast alternative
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
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

variable {s : ℂ → ℝ} {h : ℂ → ℂ}
open Complex (exp)

/-- The logarithm measures the position of the parameter relative to
the moving branch and the first member of the group. -/
public structure Region (a : ℂ) (R : ℝ) (g : ℂ → ℂ) (j n : ℕ)
    (s : ℂ → ℝ) (h : ℂ → ℂ) : Prop where
  pos : 0 < R
  center : FirstHit a n
  ana : AnalyticOnNhd ℂ g (ball a R)
  size : ∀ z ∈ ball a R, ‖z‖ ≤ 3
  scale : ContinuousOn s (ball a R)
  group : ∀ z ∈ ball a R, Grouped z (g z) j n (s z)
  hol : AnalyticOnNhd ℂ h (ball a R)
  ratio : ∀ z ∈ ball a R, ‖(quad z)^[j] (g z)‖^2 = ‖exp (h z)‖*(s z)^2
  gap : ∀ z ∈ ball a R, dist z (g z) = ‖exp (h z)-1‖*(s z)^2

@[expose] public def rate (g : ℂ → ℂ) (j : ℕ) (s : ℂ → ℝ) (z : ℂ) :=
  s z * ‖mulAt z (g z) j‖

namespace Region
variable (d₀ : Region a R g j n s h)
include d₀

public lemma uniform : ContinuousOn (rate g j s) (ball a R) := by
  apply d₀.scale.mul
  exact fun z m ↦ (continuous_slope j (d₀.ana _ m).continuousAt).continuousWithinAt

public lemma small_value (m : x ∈ ball a R) (e : ‖exp (h x)‖ ≤ 3) :
    ‖(quad x)^[j] (g x)‖^2 ≤ 3*(s x)^2 :=
  (d₀.ratio _ m).trans_le (mul_le_mul_of_nonneg_right e (sq_nonneg _))

public lemma inner_fast (m : x ∈ closedBall a (R/4)) (v : 10^24 * ‖exp (h x)‖ < 1) :
    10^6 < rate g j s x := by
  by_contra! l
  have u : AnalyticOnNhd ℂ (fun z ↦ exp (h z)) (ball a R) := fun _ t ↦ (d₀.hol _ t).cexp
  refine v.not_ge (short_minimum (F:=fun z ↦ exp (h z)) (B:=10^24) d₀.pos d₀.center u d₀.uniform
    (fun _ _ ↦ Complex.exp_ne_zero _) ?_ m l)
  intro z t q b
  have f := d₀.group _ t
  have i : 10^24 * ‖(quad z)^[j] (g z)‖^2 ≤ (s z)^2 := by
    rw [d₀.ratio _ t,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) b.le
  refine ⟨f.slow (Grouped.loose i) q,fun out ↦ ?_⟩
  obtain ⟨H,l,w,k,e⟩ := f.captured i q
  exact out H (l.trans f.index) w k e

public theorem fast (k : IsPreconnected U) (m : U ⊆ closedBall a (R/4))
    (e : ∀ z ∈ U, ‖exp (h z)‖ ≤ 3) (t : ∃ z ∈ U, 10^24 * ‖exp (h z)‖ < 1) :
    ∀ y ∈ U, 10^6 < rate g j s y := by
  obtain ⟨z,p,w⟩ := t
  have u : U ⊆ ball a R := m.trans (closedBall_subset_ball (by linarith only [d₀.pos]))
  intro y q
  by_contra! r
  obtain ⟨v,l,b⟩ := k.intermediate_value q p (d₀.uniform.mono u)
    (show (10:ℝ)^6 ∈ Icc _ _ from ⟨r,(d₀.inner_fast (m p) w).le⟩)
  have a' : rate g j s v ≤ 16 :=
    (d₀.group v (u l)).slow (d₀.small_value (u l) (e _ l)) b.le
  linarith only [a',b]

end Region

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
