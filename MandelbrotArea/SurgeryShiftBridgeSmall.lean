module

public import MandelbrotArea.SurgeryShiftBridgeLogs
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Motion of small and large relative separations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

namespace Branch
variable (u : Branch m₀ M Y F) (v : Branch m₀ M Z G)
include u v

public lemma cancel (t : z ∈ closedBall m₀.c m₀.r)
    (q : fee M m₀.H * dist (Z m₀.c) (m₀.Q m₀.c) ≤ dist (Y m₀.c) (m₀.Q m₀.c)) :
    Growth.demand M * dist (Z z) (m₀.Q z) ≤ dist (Y z) (m₀.Q z) := by
  have a := (norm_nonneg _).trans (u.bound z t)
  have e : Y m₀.c ≠ Z m₀.c := by
    intro h
    rw [h] at q
    exact (lt_mul_of_one_lt_left
      (dist_pos.mpr (v.key.ne (m₀.core.inside m₀.center))) (fee_large a)).not_ge q
  rw [dist_eq_norm,dist_eq_norm] at q ⊢
  exact Growth.shrink (f:=fun x ↦ Z x-m₀.Q x) (g:=fun x ↦ Y x-m₀.Q x)
    m₀.core m₀.center t a (v.key.ana.fun_sub m₀.ana)
    (u.key.ana.fun_sub m₀.ana) (fun _ j ↦ sub_ne_zero.mpr (v.key.ne j))
    (fun _ j ↦ sub_ne_zero.mpr (u.key.ne j))
    (fun _ j h ↦ u.key.sep v.key j (m₀.core.inside m₀.center) e (sub_left_inj.mp h.symm)) q

public lemma small (t : z ∈ closedBall m₀.c m₀.r)
    (q : fee M m₀.H * dist (Y m₀.c) (Z m₀.c) ≤ dist (Y m₀.c) (m₀.Q m₀.c)) :
    Growth.demand M * dist (Y z) (Z z) ≤ dist (Y z) (m₀.Q z) := by
  have a := (norm_nonneg _).trans (u.bound z t)
  by_cases k : Y z = Z z
  · rw [k,dist_self,mul_zero];exact dist_nonneg
  rw [dist_eq_norm,dist_eq_norm] at q ⊢
  exact Growth.shrink (f:=fun x ↦ Y x-Z x) (g:=fun x ↦ Y x-m₀.Q x)
    m₀.core m₀.center t a (u.key.ana.fun_sub v.key.ana)
    (u.key.ana.fun_sub m₀.ana)
    (fun _ j ↦ sub_ne_zero.mpr (u.key.sep v.key j (m₀.core.inside t) k))
    (fun _ j ↦ sub_ne_zero.mpr (u.key.ne j)) (fun _ j h ↦ v.key.ne j (sub_right_inj.mp h)) q

public lemma near (q : fee M m₀.H * dist (Y m₀.c) (Z m₀.c) ≤ dist (Y m₀.c) (m₀.Q m₀.c)) :
    dist (F m₀.c) (G m₀.c) < 1/2 := by
  apply lift_close (convex_closedBall _ _).isPreconnected m₀.loc m₀.center
    u.cont v.cont (u.zero.trans v.zero.symm) v.bound
  intro t h
  exact Growth.scaled (v.bound t h) (dist_pos.mpr (u.key.ne (m₀.core.inside h)))
    (u.small v h q) (u.transfer v h)

public lemma away (q : fee M m₀.H * dist (Z m₀.c) (m₀.Q m₀.c) ≤ dist (Y m₀.c) (m₀.Q m₀.c)) :
    dist (F m₀.c) 0 < 1/2 := by
  have a := (norm_nonneg _).trans (u.bound _ m₀.center)
  apply lift_close (G:=fun _ ↦ 0) (M:=M) (convex_closedBall _ _).isPreconnected
    m₀.loc m₀.center u.cont continuousOn_const u.zero (fun _ _ ↦ by simpa using a)
  intro t h
  rw [Complex.exp_zero]
  exact Growth.scaled (v.bound t h) (dist_pos.mpr (u.key.ne (m₀.core.inside h)))
    (u.cancel v h q) ((u.weight h).trans (v.weight h).symm)

end Branch

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
