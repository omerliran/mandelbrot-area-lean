module

public import MandelbrotArea.SurgerySingleDeepTerminal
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
# Lower bounds on every shifted critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public lemma first (u : i < j) (x : 0 < dist z c) (v : 0 < η) (t : η ≤ 1)
    (l : j ≤ m) (b : ∀ y, Earlier c m y → η * dist z c ≤ dist z y) :
    η*r ≤ ‖(quad c)^[i] z‖ := by
  have e : z ∈ Tube c {y | Earlier c j y} 1 η (dist z c) := by
    refine ⟨by rw [one_mul],?_⟩
    rintro y ⟨k,h,a⟩
    exact b _ ⟨k,h.trans_le l,a⟩
  simpa only [div_one] using earlier_lower v t x e a₀.pos (fun _ k ↦ a₀.prior _ k) u

public lemma clear (p : 0 < R) (u : i < m)
    (x : 0 < dist z c) (v : 0 < η) (t : η ≤ 1)
    (l : j ≤ m) (b : ∀ y, Earlier c m y → η * dist z c ≤ dist z y)
    (a : 10^6*R ≤ η^2*r) (w : 10^4*R ≤ dist z c * ‖dyn c j‖) :
    η*R ≤ ‖(quad c)^[i] z‖ := by
  have e := a₀.pos
  apply a₀.terminal p u _ x t b
  · rintro (_|k) h
    · rw [iterate_zero_apply]
      linarith only [w,p]
    rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    have y := pow_le_pow_left₀ (mul_nonneg v.le e.le) (a₀.first h x v t l b) 2
    rw [mul_pow] at y
    have f : 1 ≤ 64*r*‖dyn c j‖ := a₀.floor.trans
      (mul_le_mul_of_nonneg_right (by linarith only [a₀.deep]) (norm_nonneg (dyn c j)))
    linarith only [p,mul_le_mul_of_nonneg_right f (show 0 ≤ η^2*r by positivity),a,
      mul_le_mul_of_nonneg_right y (norm_nonneg (dyn c j))]
  linarith only [a,p,mul_le_of_le_one_left e.le (pow_le_one₀ v.le t (n:=2))]

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
