module

public import MandelbrotArea.SurgeryYoungerSigns
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Analytic.Log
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
# An omitted landing after a young center forces simultaneous phase exclusions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


public structure Window (c : ℂ) (R L : ℝ) (n m : ℕ) : Prop where
  short : m ≤ n
  earlier : Schottky.clear c R n
  later : ∀ i < m, ∀ z ∈ ball c R, critical (n+1+i) z ≠ 0
  mark : ∃ (a : ℂ) (r D : ℝ), Punctures.Core c R r D L ∧
    a ∈ closedBall c r ∧ critical n a = 0

namespace Window
variable (U₀ : Window c R L n m)
include U₀

public lemma pos : 0 < R := by
  obtain ⟨a,r,D,u,v,-⟩ := U₀.mark
  exact dist_nonneg.trans_lt (mem_ball.mp (u.inside v))

public lemma no_hit (j : i < m) (h : Pull c R i g) (u : x ∈ ball c R) :
    critical (n+1) x ≠ g x := by
  intro e
  apply U₀.later i j _ u
  rw [critical_eq,add_comm,iterate_add_apply,← critical_eq,e]
  exact h.ends x u

public theorem factor (j : i < m) (h : Pull c R i g) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c R) ∧
      (∀ x ∈ ball c R, critical (n+1) x-x = F x ^ 2 * (g x-x)) ∧
      (∀ x ∈ ball c R, (F x)^2 ≠ 1) ∧
      (∀ x, critical n x = 0 → F x = 0) := by
  have a := h.ana.fun_sub analyticOnNhd_id
  have b (x : ℂ) (u : x ∈ ball c R) : g x - x ≠ 0 :=
    sub_ne_zero.mpr (h.ne U₀.earlier (j.trans_le U₀.short) x u)
  obtain ⟨f,k,_,e⟩ := a.exists_root b (by decide : (2:ℕ) ≠ 0)
  have v (x : ℂ) (u : x ∈ ball c R) : f x ≠ 0 := by
    exact fun l ↦ b x u (by rw [e x u,l]; norm_num)
  let F := fun x ↦ critical n x / f x
  have p : AnalyticOnNhd ℂ F (ball c R) :=
    fun x u ↦ ((critical_entire n).analyticAt x).div (k x u) (v x u)
  have w (x : ℂ) (u : x ∈ ball c R) : critical (n+1) x-x = F x ^ 2 * (g x-x) := by
    rw [critical_eq,iterate_succ_apply',quad,← critical_eq,add_sub_cancel_right,e x u]
    unfold F
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (v x u))]
  have b₀ (x : ℂ) (u : x ∈ ball c R) : (F x)^2 ≠ 1 := by
    intro t
    have s := w x u
    rw [t,one_mul] at s
    exact U₀.no_hit j h u (sub_left_inj.mp s)
  exact ⟨F,p,w,b₀,fun x z ↦ by unfold F; rw [z,zero_div]⟩

public theorem ratio (j : i < m) (h : Pull c R i g) :
    ∃ q : ℂ, critical (n+1) c-c = q^2*(g c-c) ∧
      ‖q‖ ≤ size L ∧ 1 ≤ size L^2*‖q^2-1‖ := by
  have y := mem_ball_self (x:=c) U₀.pos
  obtain ⟨F,p,w,b₀,f⟩ := U₀.factor j h
  obtain ⟨x,r,D,t,l,z⟩ := U₀.mark
  have q := dist_nonneg.trans (mem_closedBall.mp l)
  exact ⟨F c,w c y,signs t l (mem_closedBall_self q) p (f x z) b₀⟩

end Window

end Younger

end
end MandelbrotArea.Periods.Surgery
