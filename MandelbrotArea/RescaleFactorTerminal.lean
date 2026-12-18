module

public import MandelbrotArea.RescaleBarrierContact
public import MandelbrotArea.RimReturnGapHullTrap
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
# A terminal preimage at the squared return scale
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

/-- The root has exactly the specified depth. The derivative at this
visit is allowed to be arbitrarily small. -/
public theorem terminal (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {i : ℕ}, c ∉ attracting →
      (∀ j ≤ i, ‖critical i c‖ ≤ B*‖critical j c‖) →
      ∃ z, (quad c)^[i] z = 0 ∧ dist z c ≤ C*‖critical i c‖^2 := by
  let M := 32*B+1
  have k : 1 < M := by unfold M;linarith
  let T := Real.exp (2*Real.log M*1)
  have t : 1 ≤ T := Real.one_le_exp_iff.mpr (by have := Real.log_nonneg k.le; positivity)
  refine ⟨16*T^2,by nlinarith only [t],?_⟩
  intro c i s h
  have o := norm_pos_iff.mpr (LocalSize.no_zero s i)
  let R := T*‖critical i c‖
  have p : 0 < R := by unfold R;positivity
  let r := ‖critical i c‖/(32*B)
  have q : 0 < r := by unfold r;positivity
  have u (j) (v : j ≤ i) : 32*r ≤ ‖critical j c‖ := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h _ v]
  by_contra! f
  have E : ∀ z ∈ ball c (16*R^2), (quad c)^[i] z ≠ 0 := by
    intro z w e
    apply (f z e).not_ge
    have F := (mem_ball.mp w).le
    unfold R at F
    rwa [mul_pow,← mul_assoc] at F
  obtain ⟨v,d,m⟩ := PhaseHull.no_disk s p (i+1)
  have j : dist c (quad c v) < 4*R^2 := by
    rw [Ramified.offset_sq]
    linarith only [pow_lt_pow_left₀ d (norm_nonneg _) (by decide : 2 ≠ 0)]
  have H (x) (y : x ∈ ball c (8*R^2)) : 1 ≤ 1/r * ‖(quad c)^[i] x‖ := by
    rw [one_div]
    have X := terminal_floor q u E (x₀:=show x ∈ ball c (16*R^2/2) by
      rwa [show 16*R^2/2=8*R^2 by ring])
    rw [← div_eq_inv_mul,one_le_div q]
    exact X
  have A : 1/r * ‖(quad c)^[i] c‖ ≤ M := by
    rw [← critical_eq,one_div,← div_eq_inv_mul,div_le_iff₀ q]
    unfold M r
    rw [add_mul,mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  rw [iterate_succ_apply] at m
  apply m.not_ge
  unfold R T
  rw [critical_eq]
  exact Contacts.harnack (by positivity : 0 < 8*R^2) (by positivity : 0 < 1/r)
    k ((iterate_entire c i).mono (subset_univ _)) H A
    (mem_ball.mpr (by rw [dist_comm];linarith only [j,sq_pos_of_pos p]) : quad c v ∈ ball c (8*R^2))
    (T:=1) (by linarith only [j])

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
