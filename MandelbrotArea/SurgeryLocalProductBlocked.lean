module

public import MandelbrotArea.SurgeryLocalProductSite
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
# A localized cost of crossing the critical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LocalProduct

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

namespace LocalSite
variable (h₀ : LocalSite c x z y n K d M T)
include h₀


public lemma suffix (v : i ≤ n)
    (a : dist (critical i c) ((quad c)^[n] z) < d*M/2)
    (e : 32*dist w c * ‖dyn c i‖ < d*M/25000) :
    ‖deriv ((quad c)^[i]) w‖ ≤ 2*‖dyn c i‖ := by
  have h := mul_pos h₀.pos h₀.slope
  have p : 0 < d*M/25000 := by positivity
  have k := family h₀.floor v p (by linarith only [h]) (by linarith only [h,h₀.near a])
  have l : ‖deriv ((quad c)^[i]) c‖ = ‖dyn c i‖ := by rw [(state _ _ _).2.deriv];rfl
  rw [← l] at e ⊢
  exact (move k e).2

public lemma blocked (v : i+j+1 = n)
    (e : dist (critical i c) ((quad c)^[n] z) < d*M/2)
    (r : 10^8*K^2*‖(quad c)^[j] z‖^2*‖dyn c i‖ < d*M) :
    ‖(quad c)^[j] x‖ ≤ 5*K*‖(quad c)^[j] z‖ ∧
    d * ‖deriv ((quad c)^[j]) x‖ ≤ 4*‖(quad c)^[j] z‖ ∧
    ‖deriv ((quad c)^[i]) ((quad c)^[j+1] x)‖ ≤ 2*‖dyn c i‖ := by
  have h : i ≤ n := by omega
  have t : dist (critical i c) y ≤ T := by linarith only [h₀.near e,mul_pos h₀.pos h₀.slope]
  have g (l) (p : l ≤ j) : 128*K*‖(quad c)^[j] z‖ < ‖critical l c‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
    linarith only [r,h₀.floor i l (by omega) t,
      mul_nonneg (sq_nonneg (K*‖(quad c)^[j] z‖)) (norm_nonneg (dyn c i))]
  obtain ⟨_,H⟩ := h₀.underlying
  obtain ⟨_,a,b⟩ := H.first (by omega : j < n) g
  refine ⟨a,b,h₀.suffix h e ?_⟩
  rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a 2)
    (norm_nonneg (dyn c i)),r,mul_pos h₀.pos h₀.slope]

end LocalSite

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
