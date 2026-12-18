module

public import MandelbrotArea.RescaleMotionEnclosure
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

/-!
# A straight deformation of the term after the critical square
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

open Perturbation
variable {J : ℂ → ℂ × ℂ → ℂ} {e : ℂ}

@[expose] public def blend (f : ℂ → ℂ) (t e : ℂ) (z : ℂ × ℂ) : ℂ :=
  z.2 + z.1 + e * t⁻¹ * (f z.2 - z.2)

public lemma deformation (a : ∀ z, AnalyticAt ℂ f z) (p : 0 < ‖t‖)
    (h : ∀ z, ‖z‖ ≤ 128 → ‖f z - z‖ ≤ ‖t‖/8) :
    Deformation (blend f t) := by
  constructor
  · intro e l
    constructor
    · intro x _ y _
      exact (analyticAt_snd.add analyticAt_fst).add
        (analyticAt_const.mul (((a y).comp analyticAt_snd).sub analyticAt_snd))
    intro x _ y d
    simp only [blend]
    rw [show y+x+e*t⁻¹*(f y-y)-y-x = e*t⁻¹*(f y-y) by ring,
      norm_mul,norm_mul,norm_inv]
    calc
      _ ≤ 1 * ‖t‖⁻¹ * (‖t‖/8) :=
        mul_le_mul (mul_le_mul_of_nonneg_right l (by positivity)) (h y d)
          (by positivity) (by positivity)
      _ = _ := by field_simp
  intro e _ x _ y _
  have b : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ z.2.2) (e,x,y) :=
    analyticAt_snd.comp analyticAt_snd
  have d : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ z.2.1) (e,x,y) :=
    analyticAt_fst.comp analyticAt_snd
  exact (b.add d).add ((analyticAt_fst.mul analyticAt_const).mul (((a y).comp b).sub b))

public lemma stable (a : ∀ z, AnalyticAt ℂ f z) (p : 0 < ‖t‖) (l : ‖t‖ < 1)
    (h : ∀ z, ‖z‖ ≤ 128 → ‖f z - z‖ ≤ ‖t‖/8)
    (d : closedBall y (16*‖t‖) ⊆ MandelbrotArea.M) (i : ℕ) :
    ‖(fun z ↦ f (z^2)+y)^[i] 0‖ ≤ 4 := by
  have q : quadratic (blend f t 0) := by
    intro x
    funext z
    simp [Perturbation.act,blend,quad]
  obtain ⟨A⟩ := (deformation a p h).atlas q
  have s (x : ℂ) : Perturbation.act (blend f t t) x = fun z ↦ f (z^2)+x := by
    funext z
    simp only [Perturbation.act,blend,mul_inv_cancel₀ (norm_pos_iff.mp p),one_mul]
    ring
  have r (x : ℂ) (k : ℕ) :
      AnalyticAt ℂ (fun z ↦ (fun u ↦ f (u^2) + z)^[k] 0) x := by
    induction k with
    | zero => exact analyticAt_const
    | succ k ih =>
      simp only [iterate_succ_apply']
      exact ((a _).comp (ih.pow 2)).add analyticAt_id
  have w := bounded (i:=i) A p l d
  simp only [Perturbation.track,s] at w
  exact w (fun x ↦ (r x i).differentiableAt)

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
