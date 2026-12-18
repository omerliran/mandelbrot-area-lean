module

public import MandelbrotArea.RescaleStrand
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform smallness of ratios of moving obstacles
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

variable {m₀ : Meeting}

@[expose] public def fee (M H : ℝ) := 2*Punctures.cost H (demand M)

public lemma fee_large (m : 0 ≤ M) : 1 < fee M H := by
  unfold fee
  linarith only [cost_one (demand_one m) H]

public lemma shrink (o : Core c R r D H) (u : t ∈ closedBall c r)
    (p : z ∈ closedBall c r) (m : 0 ≤ M)
    (a : AnalyticOnNhd ℂ f (ball c R)) (b : AnalyticOnNhd ℂ g (ball c R))
    (e : ∀ x ∈ ball c R, f x ≠ 0) (d : ∀ x ∈ ball c R, g x ≠ 0)
    (j : ∀ x ∈ ball c R, f x ≠ g x) (v : fee M H * ‖f t‖ ≤ ‖g t‖) :
    demand M * ‖f z‖ ≤ ‖g z‖ := by
  by_contra! l
  have y := (carry o p u (demand_one m) a b e d j).lower l.le
  have k := mul_pos (one_pos.trans_le (cost_one (demand_one m) H))
    (norm_pos_iff.mpr (e t (o.inside u)))
  unfold fee at v
  linarith only [k,y,v]

namespace Strand
variable (u : Strand m₀ M Y F) (v : Strand m₀ M Z G)
include u v

public lemma cancel (t : z ∈ closedBall m₀.c m₀.r)
    (q : fee M m₀.H * dist (Z m₀.c) m₀.c ≤ dist (Y m₀.c) m₀.c) :
    demand M * dist (Z z) z ≤ dist (Y z) z := by
  have a := (norm_nonneg _).trans (u.bound z t)
  have e : Y m₀.c ≠ Z m₀.c := by
    intro h
    rw [h] at q
    exact (lt_mul_of_one_lt_left
      (dist_pos.mpr (v.ne (m₀.core.inside m₀.center))) (fee_large a)).not_ge q
  obtain ⟨_,_,b⟩ := u.earlier
  obtain ⟨_,_,d⟩ := v.earlier
  rw [dist_eq_norm,dist_eq_norm] at q ⊢
  exact shrink (f:=fun x ↦ Z x-x) (g:=fun x ↦ Y x-x)
    m₀.core m₀.center t a (d.ana.fun_sub analyticOnNhd_id)
    (b.ana.fun_sub analyticOnNhd_id) (fun _ j ↦ sub_ne_zero.mpr (v.ne j))
    (fun _ j ↦ sub_ne_zero.mpr (u.ne j))
    (fun _ j h ↦ u.sep v j (m₀.core.inside m₀.center) e (sub_left_inj.mp h.symm)) q

public lemma small (t : z ∈ closedBall m₀.c m₀.r)
    (q : fee M m₀.H * dist (Y m₀.c) (Z m₀.c) ≤ dist (Y m₀.c) m₀.c) :
    demand M * dist (Y z) (Z z) ≤ dist (Y z) z := by
  have a := (norm_nonneg _).trans (u.bound z t)
  by_cases k : Y z = Z z
  · rw [k,dist_self,mul_zero];exact dist_nonneg
  obtain ⟨_,_,b⟩ := u.earlier
  obtain ⟨_,_,d⟩ := v.earlier
  rw [dist_eq_norm,dist_eq_norm] at q ⊢
  exact shrink (f:=fun x ↦ Y x-Z x) (g:=fun x ↦ Y x-x)
    m₀.core m₀.center t a (b.ana.fun_sub d.ana)
    (b.ana.fun_sub analyticOnNhd_id)
    (fun _ j ↦ sub_ne_zero.mpr (u.sep v j (m₀.core.inside t) k))
    (fun _ j ↦ sub_ne_zero.mpr (u.ne j)) (fun _ j h ↦ v.ne j (sub_right_inj.mp h)) q

end Strand

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
