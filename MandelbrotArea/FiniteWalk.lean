module

public import MandelbrotArea.MotionHop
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
# Subdivision of finite chains of points in the plane

Lengths count steps, allowing repeated vertices. Each edge can be
subdivided into the same number of steps wherever its segment is safe.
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

public inductive Walk (P : ℂ → Prop) (r : ℝ) : ℂ → ℂ → ℕ → Prop where
  | nil (x : ℂ) (h : P x) : Walk P r x x 0
  | cons {x y z : ℂ} {n : ℕ} (h : P x) (e : dist x y ≤ r) (t : Walk P r y z n) :
    Walk P r x z (n+1)

namespace Walk
variable {P Q : ℂ → Prop}

public lemma first (w : Walk P r x y n) : P x := by cases w <;> assumption
public lemma last (w : Walk P r x y n) : P y := by induction w <;> assumption

public lemma join (w : Walk P r x y n) (v : Walk P r y z m) : Walk P r x z (m+n) := by
  induction w with
  | nil => exact v
  | cons h e _ ih => exact cons h e (ih v)

public lemma segment (l : dist x y ≤ 2^m*r)
    (h : ∀ z, dist x z + dist z y ≤ dist x y → P z) :
    Walk P r x y (2^m) := by
  induction m generalizing x y with
  | zero =>
    exact cons (h x (by simp)) (by simpa using l) (nil _ (h y (by simp)))
  | succ m ih =>
    let u := (x+y)/2
    have a : dist x u = dist x y / 2 := by
      rw [dist_eq_norm,dist_eq_norm,show x-u=(x-y)/2 by unfold u; ring,norm_div,Complex.norm_two]
    have b : dist u y = dist x y / 2 := by
      rw [dist_eq_norm,dist_eq_norm,show u-y=(x-y)/2 by unfold u; ring,norm_div,Complex.norm_two]
    rw [pow_succ] at l
    rw [pow_succ,mul_two]
    apply join (y:=u)
    · apply ih (by linarith only [a,l])
      exact fun z t ↦ h _ (by linarith only [a,b,t,dist_triangle z u y])
    apply ih (by linarith only [b,l])
    exact fun z t ↦ h _ (by linarith only [a,b,t,dist_triangle x u z])

public lemma replace (f : ℂ → ℂ) (w : Walk P r x y n) (e : ∀ t, P t → Q (f t))
    (b : ∀ a b, P a → P b → dist a b ≤ r → Walk Q R (f a) (f b) m) :
    Walk Q R (f x) (f y) (m*n) := by
  induction w with
  | nil u h => rw [mul_zero]; exact nil _ (e _ h)
  | cons h t w ih =>
    rw [mul_add,mul_one]
    exact (b _ _ h w.first t).join ih

end Walk

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
