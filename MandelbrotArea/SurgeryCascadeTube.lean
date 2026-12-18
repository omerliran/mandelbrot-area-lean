module

public import MandelbrotArea.SurgeryCascadeRoot
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Recover the derivative at an arbitrary shift using precritical separation at both points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public theorem tube (s : c ∉ attracting) (l : 0 < d) (e : 0 < η)
    (q : η ≤ 1) (b : 1 ≤ B)
    (v : ∀ z, Earlier c m z → d ≤ B*dist z c)
    (u : critical p c ∈ Tube c {y | Earlier c m y} 1 η d) :
    Separated c p m (η^2*(d/(B*10^126))) := by
  let r := Real.sqrt (d/(B*10^126))
  have o := one_pos.trans_le b
  have j : 0 < r := by unfold r; positivity
  have f : r^2 = d/(B*10^126) := Real.sq_sqrt (by positivity)
  have h (z) (t : Earlier c m z) : 10^126*r^2 ≤ dist z c := by
    rw [f]
    apply le_of_mul_le_mul_left _ o
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact v _ t
  have k (i) (t : i < m) := earlier_clear s j h t
  rw [← f,← mul_pow]
  refine ⟨?_,?_⟩
  · intro i t
    have y := (mul_le_of_le_one_left j.le q).trans (show r ≤ ‖critical i c‖ by
      linarith only [j,k i t])
    exact pow_le_pow_left₀ (mul_pos e j).le y _
  intro i t
  have y := earlier_lower e q l u j k t
  rw [div_one] at y
  exact pow_le_pow_left₀ (mul_pos e j).le y _

public theorem derivative (s : c ∉ attracting) (a : 0 < A)
    (e : 0 < η) (q : η ≤ 1) (b : 1 ≤ B) (l : 0 < dist (critical p c) c)
    (v : ∀ z, Earlier c m z → dist (critical p c) c ≤ B*dist z c)
    (u : critical p c ∈ Tube c {y | Earlier c m y} 1 η (dist (critical p c) c))
    (t : Low c A (p+m)) :
    ‖dyn c p‖ ≤ 4096*A*(B*10^126)/η^2 := by
  let d := dist (critical p c) c
  have o := one_pos.trans_le b
  have h : η^2*(d/(B*10^126)) ≤ d := by
    apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ e.le q)).trans
    exact div_le_self l.le (by linarith only [b])
  have z := (tube s l e q b v u).derivative s a (by positivity) t h
  rw [le_div_iff₀ (sq_pos_of_pos e)]
  apply le_of_mul_le_mul_left _ l
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at z
  linarith only [z]

end Cascade

end
end MandelbrotArea.Periods.Surgery
