module

public import MandelbrotArea.SurgeryFiniteSheetSigns
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A sign hit bound controls both the central separation and the number of marked zeros
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


public theorem sign_bottom (q : ℕ) (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c R r D a f}, Signs f c R D q → 0 < D →
      r + 5*D ≤ R → r ≤ D*L → a ∈ closedBall c r → f a = 0 →
      1 ≤ K*‖(f c)^2-1‖ := by
  obtain ⟨K,k,h⟩ := lower q L (show (1:ℝ) ≤ 2 by norm_num)
  refine ⟨K^2,one_le_pow₀ k,?_⟩
  intro c R r D a f u p v w y e
  have l : 2*D ≤ R := by
    linarith only [v,p,dist_nonneg.trans (mem_closedBall.mp y)]
  have b (g) (j : Signs g c R D q) (t : g a = 0) : 1 ≤ K*‖1+g c‖ := by
    obtain ⟨f₀,u₀⟩ := j.affine l
    have z := h f₀ u₀ p v w y (by rw [t,add_zero,norm_div,norm_one,Complex.norm_two];norm_num)
    rw [norm_div,Complex.norm_two] at z
    linarith only [z]
  have t := b _ u.neg (by simp [e])
  rw [Pi.neg_apply,← sub_eq_add_neg] at t
  have z := one_le_mul_of_one_le_of_one_le (b _ u e) t
  rw [mul_mul_mul_comm,← sq,← norm_mul,show (1+f c)*(1-f c) = 1-(f c)^2 by ring,
    norm_sub_rev] at z
  exact z

public theorem sign_top (q : ℕ) (L : ℝ) (a : 1 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c R r D x f}, Signs f c R D q → 0 < D →
      r + 5*D ≤ R → r ≤ D*L → x ∈ closedBall c r → ‖f c‖^2 ≤ A →
      ‖f x‖ ≤ K := by
  obtain ⟨K,k,h⟩ := upper q L a
  refine ⟨2*K+1,by linarith only [k],?_⟩
  intro c R r D x f u p v w y e
  obtain ⟨f₀,u₀⟩ := u.affine (by
    linarith only [v,p,dist_nonneg.trans (mem_closedBall.mp y)])
  have b : ‖f c‖ ≤ A := le_of_sq_le_sq (e.trans (le_self_pow₀ a (by decide : 2 ≠ 0)))
    (zero_le_one.trans a)
  have t := h f₀ u₀ p v w y (by
    rw [norm_div,Complex.norm_two]
    linarith only [norm_add_le (1:ℂ) (f c),norm_one (α:=ℂ),a,b])
  rw [norm_div,Complex.norm_two] at t
  have z := norm_sub_le (1+f x) (1:ℂ)
  rw [add_sub_cancel_left,norm_one] at z
  linarith only [z,t]

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
