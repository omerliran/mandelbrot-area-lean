module

public import MandelbrotArea.RimReturnGapRotorZoom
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
# Separation persists until the marked orbit leaves the large disk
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

public lemma zoom_depth (h : Backward.Inverse c y x q (α*L^2))
    (r : ‖mulAt c x q‖ ≤ 2) (p : 0 < d) (b : d ≤ 2*ε*L^2)
    (t : 0 < L) (w : (quad c)^[k] z = 0) (j : ℕ)
    (e : ∀ i < j, 16*ε*‖(zoom c x q d)^[i] ((z-x)/(d:ℂ))‖ < α) :
    q*j ≤ k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have J := ih (fun i a ↦ e i (Nat.lt_succ_of_lt a))
    have V := zoom_domain (x:=x) p b t (e j (Nat.lt_succ_self _))
    rw [zoom_iter p] at V
    have W := (range h r V).2
    rw [Nat.mul_succ]
    by_contra! F
    exact W (k-q*j) (by omega) (suffix_point w J)

public lemma zoom_dist (p : 0 < d) (j : ℕ) :
    dist ((quad c)^[q*j] z) z =
      d * dist ((zoom c x q d)^[j] ((z-x)/(d:ℂ))) ((z-x)/(d:ℂ)) := by
  rw [← zoom_iter (x:=x) p,dist_eq_norm,dist_eq_norm]
  have U : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have V (y : ℂ) : x+(d:ℂ)*y-z = (d:ℂ)*(y-(z-x)/(d:ℂ)) := by
    rw [mul_sub,mul_div_cancel₀ _ U]
    ring
  rw [V,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]

public theorem zoom_separated (h : Backward.Inverse c y x q (α*L^2)) (l : 0 < q)
    (r : ‖mulAt c x q‖ ≤ 2) (p : 0 < d) (b : d ≤ 2*ε*L^2)
    (t : 0 < L) (w : (quad c)^[k] z = 0)
    (a : ∀ i, 0 < i → i ≤ k → d ≤ B*dist ((quad c)^[i] z) z)
    (j : ℕ) (u : 0 < j)
    (e : ∀ i < j, 16*ε*‖(zoom c x q d)^[i] ((z-x)/(d:ℂ))‖ < α) :
    1 ≤ B*dist ((zoom c x q d)^[j] ((z-x)/(d:ℂ))) ((z-x)/(d:ℂ)) := by
  have H := a _ (Nat.mul_pos l u) (zoom_depth h r p b t w j e)
  rw [zoom_dist (x:=x) p] at H
  apply le_of_mul_le_mul_left _ p
  linarith only [H]

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
