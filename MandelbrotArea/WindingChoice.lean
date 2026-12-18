module

public import MandelbrotArea.UniqueOmission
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
Finding two omitted logarithmic values with finitely many crossings

A crossing uses at most one of the candidate pairs. Squaring identifies
the two signs, so a set of size p leaves a free pair among p+1 choices.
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

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Complex (exp)

@[expose] public def turn (j : ℕ) := (((j+1:ℕ):ℂ))*winding

public lemma turn_ne (j : ℕ) : turn j ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) winding_ne

public lemma turn_exp (j : ℕ) : exp (turn j) = 1 := by
  rw [turn,Complex.exp_nat_mul,show exp winding = 1 from Complex.exp_two_pi_mul_I,one_pow]

public lemma norm_turn (j : ℕ) : ‖turn j‖ = (j+1:ℝ)*‖winding‖ := by
  rw [turn,norm_mul,Complex.norm_natCast]
  push_cast
  rfl

public lemma turn_injective : Injective (fun j ↦ (turn j)^2) := by
  intro i j e
  have v := congrArg norm e
  simp only [norm_pow] at v
  have u : ‖turn i‖ = ‖turn j‖ := by
    nlinarith only [v,norm_pos_iff.mpr (turn_ne i),norm_pos_iff.mpr (turn_ne j)]
  rw [norm_turn,norm_turn] at u
  exact_mod_cast (add_right_cancel (mul_right_cancel₀ (norm_ne_zero_iff.mpr winding_ne) u))

public lemma free_turn (I : Finset ℂ) (d : I.card ≤ p) (f : ℂ → ℂ) :
    ∃ j ≤ p, ∀ t ∈ I, (f t)^2 ≠ (turn j)^2 := by
  classical
  by_contra! v
  have h : (Finset.range (p+1)).image (fun j ↦ (turn j)^2) ⊆
      I.image (fun t ↦ (f t)^2) := by
    intro y k
    obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp k
    exact Finset.mem_image.mpr (v j (Nat.le_of_lt_succ (Finset.mem_range.mp m)))
  have w := (Finset.card_le_card h).trans (Finset.card_image_le.trans d)
  rw [Finset.card_image_of_injective _ turn_injective,Finset.card_range] at w
  exact Nat.not_succ_le_self _ w

public structure Limited (f : ℂ → ℂ) (b : ℂ) (R : ℝ) (p : ℕ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball b R)
  nz : ∀ t ∈ ball b R, f t ≠ 0
  level : ∃ I : Finset ℂ, I.card ≤ p ∧ ∀ t ∈ ball b R, f t = 1 → t ∈ I

public lemma Limited.inv (h : Limited f b R p) :
    Limited (fun z ↦ (f z)⁻¹) b R p := by
  obtain ⟨I,v,e⟩ := h.level
  exact ⟨fun _ z ↦ (h.ana _ z).inv (h.nz _ z),fun _ z ↦ inv_ne_zero (h.nz _ z),
    I,v,fun _ q t ↦ e _ q (inv_eq_one.mp t)⟩

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
