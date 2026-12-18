module

public import MandelbrotArea.SurgeryInnerBridgeProduct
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
# A derivative floor independent of the distance to the critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

namespace Site
variable (h₀ : Site c x z n K d M)
include h₀

public theorem inverse (p : 0 < R) (u : 10^11*K^2*R ≤ d*M) :
    Backward.Inverse c ((quad c)^[n] z) z n R := by
  have o := one_le_pow₀ (n:=2) h₀.large
  have j : 514*R < d*M := by
    linarith only [mul_le_mul_of_nonneg_right o p.le,u,p]
  have w : Cascade.Wide c n R := fun i k l ↦ j.trans_le (h₀.floor i k l)
  refine Cascade.lift p (fun i l ↦ Cascade.family p w i l.le) ?_
  intro i l
  have a := h₀.product (i:=i) (j:=n-i-1) (by omega)
  rw [show n-i = n-i-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg K)
  linarith only [u,a,mul_pos (one_pos.trans_le o) p]

public theorem rate : M ≤ 10^13*K^3*‖deriv ((quad c)^[n]) z‖ := by
  by_contra! t
  let R := d*M/(10^11*K^2)
  have a := h₀.pos
  have b := h₀.slope
  have u := one_pos.trans_le h₀.large
  have p : 0 < R := by unfold R; positivity
  have l : 10^11*K^2*R ≤ d*M := le_of_eq (mul_div_cancel₀ _ (by positivity))
  have g : 32*dist x z * ‖deriv ((quad c)^[n]) z‖ < R := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_left t a,mul_pos a b,
      mul_le_mul_of_nonneg_right h₀.span
        (by positivity : 0 ≤ K^2*‖deriv ((quad c)^[n]) z‖)]
  have k := h₀.base.trans (move (h₀.inverse p l) g).2
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=3) h₀.large)
    (norm_nonneg (deriv ((quad c)^[n]) z)),k,t,b]

end Site

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
