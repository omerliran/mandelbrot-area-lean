module

public import MandelbrotArea.OppositeSpanBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transporting endpoint coordinates under a deck transformation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {P g : ℂ → ℂ} {L₀ R₀ : ℂ}

public theorem ClosedDeck.carry (w₀ : ClosedDeck P g) (d : Ends L₀ R₀) :
    Ends (g L₀) (g R₀) :=
  ⟨w₀.edge _ d.left,w₀.edge _ d.right,fun e ↦ d.distinct (w₀.closed.injOn
    (mem_closedBall_zero_iff.mpr d.left.le) (mem_closedBall_zero_iff.mpr d.right.le) e)⟩

private lemma Ends.ratio_constant (d : Ends L₀ R₀) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ≠ R₀, target L₀ R₀ z = c * ((z-L₀)/(z-R₀)) := by
  have h : R₀ ≠ 0 := norm_ne_zero_iff.mp (d.right.trans_ne one_ne_zero)
  refine ⟨2 * Complex.I * R₀ / (L₀ - R₀),
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h)
      (sub_ne_zero.mpr d.distinct),?_⟩
  intro z i
  unfold target flatten
  field_simp [sub_ne_zero.mpr d.distinct,sub_ne_zero.mpr d.distinct.symm,
    sub_ne_zero.mpr i,sub_ne_zero.mpr i.symm]
  ring

/-- Differences from the two transported endpoints have a common
variable denominator. Taking their quotient leaves a constant factor. -/
public theorem ClosedDeck.factor (w₀ : ClosedDeck P g) (d : Ends L₀ R₀) :
    ∃ v : ℂ, ∀ z ∈ closedBall (0:ℂ) 1, z ≠ R₀ →
      target (g L₀) (g R₀) (g z) = v * target L₀ R₀ z := by
  obtain ⟨c,n,t⟩ := d.ratio_constant
  obtain ⟨b,_,s⟩ := (w₀.carry d).ratio_constant
  obtain ⟨a,i,v,_,form⟩ := w₀.form
  have den {x : ℂ} (j : x ∈ closedBall (0:ℂ) 1) : 1 - conj a * x ≠ 0 := by
    have h : ‖conj a * x‖ < 1 := by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.mp j)).trans_lt
        (mem_ball_zero_iff.mp i)
    exact sub_ne_zero.mpr (fun e ↦ h.ne ((congrArg norm e.symm).trans norm_one))
  have eq {x : ℂ} (j : x ∈ closedBall (0:ℂ) 1) :
      g x * (1 - conj a * x) = v * (a - x) := by
    rw [form x j,mobius_def,← mul_div_assoc,div_mul_cancel₀ _ (den j)]
  let m := (g L₀ * conj a - v) / (g R₀ * conj a - v)
  refine ⟨b * m / c,?_⟩
  intro z j nz
  have ne : g z ≠ g R₀ := fun e ↦
    nz (w₀.closed.injOn j (mem_closedBall_zero_iff.mpr d.right.le) e)
  have diff {x : ℂ} (u : ‖x‖ = 1) :
      (g z - g x) * (1 - conj a * z) = (g x * conj a - v) * (z - x) := by
    linear_combination eq j - eq (mem_closedBall_zero_iff.mpr u.le)
  have ratio : (g z - g L₀) / (g z - g R₀) = m * ((z - L₀) / (z - R₀)) := by
    unfold m
    rw [← mul_div_mul_right (g z - g L₀) (g z - g R₀) (den j),
      diff d.left,diff d.right,div_mul_div_comm]
  rw [s _ ne,t _ nz,ratio,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ n]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
