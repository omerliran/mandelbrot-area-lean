module

public import MandelbrotArea.SurgeryEarlySplitFar
public import MandelbrotArea.RimReturnGapTubeQuiet
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Propagation of a relative lower bound on a thick orbit path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InitialTube

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured

public theorem ratio (q : 0 < ε) (b : 1 ≤ B) (v : Capacity K ε m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ} {c x : ℂ} {S : Set ℂ} {f : ℂ → ℂ},
      0 < d → (∀ z ∈ S, dist z c ≤ K*d) → x ∈ S →
      Growth.Crossing S (ε*d) c x → AnalyticOnNhd ℂ f univ → 0 < ‖f c‖ →
      (∀ z ∈ S, ∀ y ∈ ball z (2*(ε*d)), ‖f c‖ ≤ B*‖f y‖) →
        d*‖deriv f x / f x‖ ≤ C := by
  let L := 2*B^2
  let A := Real.log L
  have u : 1 < L := by unfold L; linarith only [one_le_pow₀ b (n:=2)]
  have a : 0 < A := Real.log_pos u
  refine ⟨max 1 (4*(3^(2*m+1)*A)/ε),le_max_left _ _,?_⟩
  intro d c x S f p r w h t y g
  let D := L/‖f c‖^2
  have e : 0 < D := div_pos (one_pos.trans u) (sq_pos_of_pos y)
  have H (z) (k : z ∈ S) (w) (l : w ∈ ball z (2*(ε*d))) : 1 < D*‖f w‖^2 := by
    unfold D L
    rw [div_mul_eq_mul_div,one_lt_div (sq_pos_of_pos y)]
    linarith only [pow_le_pow_left₀ y.le (g _ k _ l) 2,sq_pos_of_pos y]
  let P (i : ℕ) (z : ℂ) := Real.log (D*‖f z‖^2) ≤ 3^i*A
  have Y : P (2*m+1) x := by
    apply Growth.propagate (P:=P) v p r h
    · unfold P D
      rw [div_mul_cancel₀ _ (sq_pos_of_pos y).ne',pow_zero,one_mul]
    · intro i z Z
      exact Z.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.le_succ i)) a.le)
    intro i z Z w _ l I
    have V : w ∈ ball z (2*(ε*d)) := by rw [mem_ball,dist_comm];linarith only [l,mul_pos q p]
    have X := PhaseFlat.logarithm e (by positivity) V (T:=1) (by linarith only [l])
      ((t.fun_pow 2).mono (subset_univ _)) (by
        intro w₀ t₀
        rw [norm_pow]
        exact H _ Z _ t₀)
    rw [norm_pow,norm_pow] at X
    unfold P at I ⊢
    rw [pow_succ (3:ℝ) i]
    linarith only [I,X]
  have U := PhaseFlat.derivative_log (show 0 < 2*(ε*d) by positivity)
    e (t.mono (subset_univ _)) (H _ w)
  have W : 0 < ‖f x‖ := pos_of_mul_pos_right
    (y.trans_le (g _ w _ (mem_ball_self (by positivity)))) (zero_le_one.trans b)
  apply le_trans _ (le_max_right _ _)
  rw [norm_div,← mul_div_assoc,div_le_div_iff₀ W q]
  unfold P at Y
  linarith only [U,mul_le_mul_of_nonneg_right Y W.le,
    show 0 < (3:ℝ)^(2*m+1)*A*‖f x‖ by positivity]

end InitialTube

end
end MandelbrotArea.Periods.Surgery
