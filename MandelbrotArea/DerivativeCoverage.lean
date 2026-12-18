module

public import MandelbrotArea.DerivativeRegion
public import MandelbrotArea.OrbitContact
public import MandelbrotArea.CubicVacancy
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
Coverage from a single exact center in the connected derivative sublevel set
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

@[expose] public def isolated (c : ℂ) (n : ℕ) (L : ℝ) :=
  (∀ x ∈ piece c (n+1) L, ∀ i < n, critical i x ≠ 0) ∧
  Set.Subsingleton {x ∈ piece c (n+1) L | critical n x = 0}

public lemma simple (v : FirstHit x n) :
    deriv (fun z ↦ dyn z (n+1)) x = centerDerivative x n := by
  rw [next_change,v.hit,zero_mul,add_zero,centerDerivative]
  ring

public lemma exact_center (v : FirstHit a n) :
    ∃ H : ↑components, (central H).val = a ∧ period H = n+1 := by
  obtain ⟨H,rfl,h⟩ := LocalSize.hit v.hit
  have u := Nat.le_of_dvd (Nat.succ_pos _) h
  refine ⟨H,rfl,le_antisymm u (le_of_not_gt fun l ↦ ?_)⟩
  have p := period_pos H
  exact v.earlier (period H-1) (by omega) (central_hit H).hit

public theorem inner_control (v : 16*‖dyn c (n+1)‖ < L) (s : isolated c n L) :
    ∃ H : ↑components, period H = n+1 ∧ (central H).val ∈ piece c (n+1) L ∧
      dist c (central H).val * jac H ≤ 2*‖dyn c (n+1)‖ := by
  have p : 0 < L := by linarith only [v,norm_nonneg (dyn c (n+1))]
  have h : ‖dyn c (n+1)‖ < L := by linarith only [v,p]
  have y (x) (u : x ∈ piece c (n+1) L) (z : dyn x (n+1) = 0) : FirstHit x n := by
    rw [dyn_succ] at z
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
      (dyn_before_return (s.1 _ u)))).resolve_left two_ne_zero,s.1 _ u⟩
  obtain ⟨x,f,g⟩ := root (Nat.succ_pos n) h
  have d := y _ f g
  obtain ⟨H,rfl,w⟩ := exact_center d
  have b : OneRoot (piece c (n+1) L) (fun z ↦ dyn z (n+1)) L (central H).val :=
    ⟨region c (Nat.succ_pos _) p,f,g,by rw [simple d]; exact centerDerivative_ne d.hit d.earlier,
      fun _ u e ↦ s.2 ⟨u,(y _ u e).hit⟩ ⟨f,d.hit⟩⟩
  refine ⟨H,w,f,?_⟩
  have t := b.distance (piece_mem h) v
  rw [simple d] at t
  rw [jac,w,Nat.add_sub_cancel]
  exact t

public theorem coverage (a : 0 < A) (w : ∃ᶠ n in atTop,
    ‖dyn c (n+1)‖ ≤ A ∧ isolated c n (32*A)) : Ample c := by
  apply infinite_scores (show 0 < (2*A)^2 by positivity)
  intro f
  have k := (f.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨b,t⟩,u⟩ := (w.and_eventually k).exists
  obtain ⟨H,p,_,v⟩ := inner_control (by linarith only [a,b]) t
  have m := u H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le)
    (v.trans (by linarith only [b])) 2)
  omega

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
