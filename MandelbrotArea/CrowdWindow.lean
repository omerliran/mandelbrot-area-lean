module

public import MandelbrotArea.CrowdPeak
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
Large derivatives force a round window even in a cluster of same-period centers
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
open Complex (exp)
namespace Crowd
open Double
variable {h F : ℂ → ℂ} {d M : ℝ}

open Shape

public lemma window_of_peak (p : 0 < A) (w : clear a R n) (e : critical n b = 0)
    (l : A * rate A ≤ score a R n b) :
    ∃ (H : ↑components) (r : ℝ), period H = n+1 ∧ Shape.Window H r ∧
      8*r + dist (central H).val a ≤ R ∧ r*jac H = A/16384 := by
  obtain ⟨x,q,r,h,t,v,d⟩ := select w p e l
  obtain ⟨H,rfl,m⟩ := LocalSize.hit t
  have i := period_pos H
  have y := Nat.le_of_dvd (Nat.succ_pos n) m
  have k : period H = n+1 := by
    by_contra g
    exact w _ q (period H-1) (by omega) (central_hit H).hit
  have j : jac H = ‖centerDerivative (central H).val n‖ := by
    unfold jac; rw [k,Nat.add_sub_cancel]
  refine ⟨H,width r A/8,k,?_,?_,?_⟩
  · rw [Shape.Window,k,Nat.add_sub_cancel,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
    exact ⟨mem_ball_self h.positive,fun _ u ↦ h.free _ (h.inner (h.sub u)),
      t,fun _ u g ↦ (h.separate t u g).symm⟩
  · linarith only [v,h.width_le,h.pos]
  · have z := rate_pos p.le
    rw [j,width]
    field_simp
    linarith only [d]

@[expose] public def cost (B : ℝ) := (16384*B) * rate (16384*B)

public lemma cost_pos (p : 0 < B) : 0 < cost B :=
  mul_pos (by positivity) (rate_pos (by positivity))

public theorem window (p : 0 < B) (w : clear a R n) (e : critical n b = 0)
    (l : cost B ≤ score a R n b) :
    ∃ (H : ↑components) (r : ℝ), period H = n+1 ∧ Shape.Window H r ∧
      8*r + dist (central H).val a ≤ R ∧ r*jac H = B := by
  obtain ⟨H,r,h,v,u,d⟩ := window_of_peak (show 0 < 16384*B by positivity) w e l
  exact ⟨H,r,h,v,u,by linarith only [d]⟩

public theorem pair (p : 0 < B) (o : 0 < R) (w : clear a (2*R) n)
    (hit : critical n a = 0) (e : a ≠ z)
    (b : z ∈ ball a (width R (16384*B))) (t : critical n z = 0) :
    ∃ (H : ↑components) (r : ℝ), period H = n+1 ∧ Shape.Window H r ∧
      8*r + dist (central H).val a ≤ 2*R ∧ r*jac H = B := by
  obtain ⟨x,u,y,l⟩ := crowded o (show 0 ≤ 16384*B by positivity) w hit e b t
  apply window p w y
  exact l.le.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mem_closedBall.mp u]) (norm_nonneg _))

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
