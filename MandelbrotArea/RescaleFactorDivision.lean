module

public import MandelbrotArea.RescaleFactorLocal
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
# Dividing by the moving precritical factor throughout the filled set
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

public lemma continuous_iter (v : Continuous Y) (i : ℕ) :
    Continuous (fun x ↦ (quad x)^[i] (Y x)) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    simp only [iterate_succ_apply',quad]
    exact (ih.pow 2).add continuous_id

public lemma divide (v : Continuous Y) (d : AnalyticOnNhd ℂ Y U)
    (h : Differentiable ℂ f) (i : ℕ) :
    ∃ g : ℂ → ℂ, Continuous g ∧ AnalyticOnNhd ℂ g U ∧
      ∀ x, (quad x)^[i] (f x) - (quad x)^[i] (Y x) = (f x - Y x)*g x := by
  induction i with
  | zero => exact ⟨fun _ ↦ 1,continuous_const,analyticOnNhd_const,fun x ↦ (mul_one _).symm⟩
  | succ i ih =>
    obtain ⟨G,p,a,l⟩ := ih
    refine ⟨fun x ↦ G x*((quad x)^[i] (f x)+(quad x)^[i] (Y x)),
      p.mul ((continuous_iter h.continuous i).add (continuous_iter v i)),
      fun x t ↦ (a x t).mul (((analytic_iterates (f:=id) (g:=f) (U:=U) analyticOnNhd_id
        (fun x _ ↦ h.analyticAt x) i) x t).add ((analytic_iterates analyticOnNhd_id d i) x t)),fun x ↦ ?_⟩
    rw [← mul_assoc,← l,iterate_succ_apply',iterate_succ_apply',quad,quad]
    ring

public theorem remove (h : ∀ x ∈ S, (quad x)^[i] (Y x) = 0)
    (w : ∀ x ∈ S, critical i x ≠ 0) (v : Continuous Y)
    (d : AnalyticOnNhd ℂ Y (interior S)) (j : ℕ) :
    ∃ F : ℂ → ℂ, ContinuousOn F S ∧ AnalyticOnNhd ℂ F (interior S) ∧
      (∀ x ∈ S, critical (j+1+i) x * (x-Y x) =
        (critical (j+1) x - Y x) * F x * critical i x) ∧
      ∀ x ∈ S, critical j x = 0 → F x = 1 := by
  obtain ⟨g,e,r,G⟩ := divide v d (critical_entire (j+1)) i
  let F (x) := g x * (x-Y x) / critical i x
  refine ⟨F,(e.mul (continuous_id.sub v)).continuousOn.div
    (critical_entire i).continuous.continuousOn w,
    fun x t ↦ ((r x t).mul (analyticAt_id.sub (d x t))).div
      ((critical_entire i).analyticAt x) (w x (interior_subset t)),?_,?_⟩
  · intro x t
    have J := G x
    rw [h x t,sub_zero,critical_eq,← iterate_add_apply,Nat.add_comm i,← critical_eq,← critical_eq] at J
    unfold F
    rw [J,mul_assoc (critical (j+1) x - Y x) _ (critical i x),div_mul_cancel₀ _ (w x t)]
    ring
  intro x t o
  have E : critical (j+1) x = x := by simp [critical,o]
  have J := G x
  rw [E,h x t,sub_zero,← critical_eq] at J
  unfold F
  rw [mul_comm,← J,div_self (w x t)]

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
