module

public import MandelbrotArea.SurgeryPressureMultiples
public import MandelbrotArea.RescaleAlong
public import MandelbrotArea.RescaleRecordBase
public import MandelbrotArea.EqualEstimate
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
# Two omitted signs and a marked zero on the same parameter disk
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

@[expose] public def size (L : ℝ) := 2*Punctures.cost L 2+1

public lemma size_one (L : ℝ) : 1 ≤ size L := by
  rw [size]
  linarith only [Punctures.cost_one (by norm_num : (1:ℝ) ≤ 2) L]

public lemma sign (u : Punctures.Core c R r D L)
    (j : a ∈ closedBall c r) (k : x ∈ closedBall c r)
    (h : AnalyticOnNhd ℂ f (ball c R)) (e : f a = 0)
    (b : ∀ y ∈ ball c R, (f y)^2 ≠ 1) :
    ‖f x‖ ≤ size L ∧ 1 ≤ size L * ‖1 + f x‖ := by
  let g := fun z ↦ (1 + f z)/2
  have v : Punctures.Omits g c R := by
    refine ⟨fun y m ↦ (analyticAt_const.add (h y m)).div_const,?_,?_⟩
    · intro y m
      apply div_ne_zero _ two_ne_zero
      intro t
      have q : f y = -1 := eq_neg_of_add_eq_zero_right t
      exact b _ m (by rw [q,neg_sq,one_pow])
    intro y m t
    have w := (div_eq_one_iff_eq two_ne_zero).mp t
    have q : f y = 1 := add_left_cancel (w.trans (one_add_one_eq_two (R:=ℂ)).symm)
    exact b _ m (by rw [q,one_pow])
  have z : ‖g a‖ = 1/2 := by unfold g; rw [e,add_zero,norm_div,norm_one,Complex.norm_two]
  have y := u.apply j k v (show (1:ℝ) ≤ 2 by norm_num) (by linarith only [z])
  have w := u.apply j k v.inv (show (1:ℝ) ≤ 2 by norm_num) (by
    rw [norm_inv,z]; norm_num)
  have t := norm_pos_iff.mpr (v.nz _ (u.inside k))
  rw [norm_inv,← one_div,div_le_iff₀ t] at w
  unfold g at y w t
  rw [norm_div,Complex.norm_two] at y w t
  have m := norm_sub_le (1+f x) (1:ℂ)
  rw [add_sub_cancel_left,norm_one] at m
  rw [size]
  exact ⟨by linarith only [m,y],by linarith only [t,w]⟩

public theorem signs (u : Punctures.Core c R r D L)
    (j : a ∈ closedBall c r) (k : x ∈ closedBall c r)
    (h : AnalyticOnNhd ℂ f (ball c R)) (e : f a = 0)
    (b : ∀ y ∈ ball c R, (f y)^2 ≠ 1) :
    ‖f x‖ ≤ size L ∧ 1 ≤ size L ^ 2 * ‖(f x)^2 - 1‖ := by
  obtain ⟨l,p⟩ := sign u j k h e b
  have y := (sign (f:=-f) u j k h.neg (by simp [e]) (by simpa using b)).2
  rw [Pi.neg_apply,← sub_eq_add_neg] at y
  have v := one_le_mul_of_one_le_of_one_le p y
  rw [mul_mul_mul_comm,← sq,← norm_mul,show (1+f x)*(1-f x) = 1-(f x)^2 by ring,
    norm_sub_rev] at v
  exact ⟨l,v⟩

end Younger

end
end MandelbrotArea.Periods.Surgery
