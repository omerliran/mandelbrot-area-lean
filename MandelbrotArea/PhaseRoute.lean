module

public import MandelbrotArea.RouteNearby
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
# Chains of overlapping parameter disks carrying a distinguished preimage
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

open Cluster

open Preimages
namespace Route

/-- Only the specified pull must continue along each edge. -/
public inductive Walk (n : ℕ) (D : ℝ) : ℕ → ℂ → ℂ → Prop
  | stop (x : ℂ) {g : ℂ → ℂ} (pull : Pull x (reach*D) n g) (hit : g x = x) : Walk n D 0 x x
  | take {x y : ℂ} {m : ℕ} {g : ℂ → ℂ} (pull : Pull x (reach*D) n g)
      (step : dist y x ≤ D) (tail : Walk n D m y (g y)) : Walk n D (m+1) x (g x)

public theorem near (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {x z : ℂ} {D : ℝ} {n : ℕ}, 0 < D → reach*D ≤ 2 →
      Walk n D m x z → Marked.Close x z n B := by
  induction m with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro x z D n _ _ w
    cases w
    exact Marked.contact _ _
  | succ m ih =>
    obtain ⟨B,b,w⟩ := ih
    refine ⟨3*B^2+2,by linarith only [sq_nonneg B],?_⟩
    intro x z D n p t v
    cases v with
    | take h l s =>
      exact travel p t h l (mem_ball_self (by positivity)) b (w p t s)

public structure Site (c x : ℂ) (g : ℂ → ℂ) (n : ℕ) (D L B : ℝ) : Prop where
  ref : c ∉ attracting
  pos : 0 < D
  unit : reach*D ≤ 2
  distance : dist c x ≤ L*D
  one : 1 ≤ B
  pull : Pull x (reach*D) n g
  near : ∀ y ∈ ball x (16*D), Marked.Close y (g y) n B

public theorem site (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c x y : ℂ} {D L : ℝ} {n : ℕ} {g : ℂ → ℂ}, c ∉ attracting →
    0 < D → reach*D ≤ 2 → dist c x ≤ L*D → Pull x (reach*D) n g →
    dist y x ≤ D → Walk n D m y (g y) → Site c x g n D L B := by
  obtain ⟨B,b,w⟩ := near m
  refine ⟨3*B^2+2,by linarith only [sq_nonneg B],?_⟩
  intro c x y D L n g s p t d v e a
  exact ⟨s,p,t,d,by linarith only [sq_nonneg B],v,fun _ q ↦ travel p t v e q b (w p t a)⟩

public theorem Walk.branch (w : Walk n D m x z) : ∃ g, Pull x (reach*D) n g ∧ g x = z := by
  cases w with
  | stop x h e => exact ⟨_,h,e⟩
  | take h _ _ => exact ⟨_,h,rfl⟩

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
