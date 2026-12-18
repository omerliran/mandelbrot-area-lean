module

public import MandelbrotArea.SurgeryDoubleStart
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
# Absolute precritical geometry after order one over the depth many turns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


@[expose] public def constant : ℝ := 10^53

public lemma constant_large : 1 ≤ constant := by unfold constant; norm_num

public lemma select (p : 0 < t) (h : t ≤ 1) :
    ∃ j : ℕ, 1/2 ≤ 2^j*t ∧ 2^j*t ≤ 1 := by
  obtain ⟨j,b,l⟩ := exists_nat_pow_near ((one_le_div p).mpr h)
    (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ',div_lt_iff₀ p] at l
  exact ⟨j,by linarith only [l],(le_div_iff₀ p).mp b⟩

public lemma Grid.weaken (d : Grid c p n A y w) (p₀ : 0 ≤ A) (h : A ≤ B) (l : n ≤ m) :
    ∃ i ≤ m, (quad c)^[i] y = 0 ∧ (∃ j ≤ m, (quad c)^[j] w = 0) ∧
      0 < dist y p ∧
      (∀ z, ∀ j, (quad c)^[j] z = 0 → dist y p ≤ B^2*dist z p) ∧
      dist y p ≤ Real.exp B * dist w y ∧ dist w y ≤ Real.exp B * dist y p := by
  obtain ⟨i,l₁,o⟩ := d.first
  obtain ⟨j,l₂,r⟩ := d.second
  have t := Real.exp_le_exp.mpr h
  exact ⟨i,l₁.trans l,o,⟨j,l₂.trans l,r⟩,d.positive,fun _ _ u ↦
    (d.reach _ _ u).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p₀ h 2) dist_nonneg),
    d.lower.trans (mul_le_mul_of_nonneg_right t dist_nonneg),
    d.upper.trans (mul_le_mul_of_nonneg_right t dist_nonneg)⟩

public theorem uniform (d : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (u : 1 ≤ k*(1-‖mulAt c p (n+1)‖)) :
    ∃ y w, ∃ i ≤ (n+1)*k, (quad c)^[i] y = 0 ∧
      (∃ j ≤ (n+1)*k, (quad c)^[j] w = 0) ∧ 0 < dist y p ∧
      (∀ z, ∀ j, (quad c)^[j] z = 0 → dist y p ≤ constant^2*dist z p) ∧
      dist y p ≤ Real.exp constant * dist w y ∧ dist w y ≤ Real.exp constant * dist y p := by
  have p₀ := sub_pos.mpr d.multiplier_lt
  obtain ⟨j,b,l⟩ := select p₀ (sub_le_self _ (norm_nonneg _))
  obtain ⟨y,w,g⟩ := dyadic d h j l
  have r : 2^j ≤ k := by
    exact_mod_cast le_of_mul_le_mul_right (l.trans u) p₀
  have f := mul_pos (by positivity : 0 < (2:ℝ)^j) p₀
  exact ⟨y,w,g.weaken (by unfold scale; positivity) (scale_small b) (Nat.mul_le_mul_left _ r)⟩

end Double

end
end MandelbrotArea.Periods.Surgery
