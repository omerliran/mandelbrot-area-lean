module

public import MandelbrotArea.RimReturnGapRotorError
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The return map at the moving derivative scale
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Rotor
variable {θ ν μ : ℝ}

@[expose] public def zoom (c x : ℂ) (q : ℕ) (d : ℝ) (w : ℂ) :=
  ((quad c)^[q] (x+(d:ℂ)*w)-x)/(d:ℂ)

public lemma zoom_zero :
    zoom c x q d 0 = ((quad c)^[q] x-x)/(d:ℂ) := by simp [zoom]

public lemma zoom_iter (p : 0 < d) (j : ℕ) :
    x+(d:ℂ)*(zoom c x q d)^[j] ((z-x)/(d:ℂ)) = (quad c)^[q*j] z := by
  have U : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  induction j with
  | zero => simp [mul_div_cancel₀ _ U]
  | succ j ih =>
    rw [iterate_succ_apply',zoom,mul_div_cancel₀ _ U,add_sub_cancel,ih,
      Nat.mul_succ,Nat.add_comm,iterate_add_apply]

public lemma zoom_domain (p : 0 < d) (h : d ≤ 2*ε*L^2) (t : 0 < L)
    (e : 16*ε*‖w‖ < α) : dist (x+(d:ℂ)*w) x < (α*L^2)/8 := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  linarith only [mul_lt_mul_of_pos_right e (sq_pos_of_pos t),
    mul_le_mul_of_nonneg_right h (norm_nonneg w)]

public theorem zoom_error (h : Backward.Inverse c y x q (α*L^2))
    (s : (quad c)^[q] x = y) (r : ‖mulAt c x q‖ ≤ 2)
    (p : 0 < d) (b : d ≤ 2*ε*L^2) (t : 0 < L) (e : 16*ε*‖w‖ < α) :
    α*‖zoom c x q d w-(zoom c x q d 0+mulAt c x q*w)‖ ≤ 256*ε*‖w‖^2 := by
  have V := approximation h r (zoom_domain p b t e)
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at V
  have X : zoom c x q d w-(zoom c x q d 0+mulAt c x q*w) =
      ((quad c)^[q] (x+(d:ℂ)*w)-y-mulAt c x q*((d:ℂ)*w))/(d:ℂ) := by
    rw [zoom_zero,s,zoom]
    have U := Complex.ofReal_ne_zero.mpr p.ne'
    field_simp
    ring
  rw [X,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← mul_div_assoc,
    div_le_iff₀ p]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos t)
  linarith only [V,mul_le_mul_of_nonneg_right b
    (mul_nonneg p.le (sq_nonneg ‖w‖))]

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
