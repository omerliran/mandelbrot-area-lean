module

public import MandelbrotArea.RimReturnGapRigidMark
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# The minimum modulus on the marked orbit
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Marked.preimage (h : Marked c y k L T) (t : 1 ≤ T) (p : 0 < L) :
    ∃ x, quad c x = y ∧ ‖x‖ ≤ T*L ∧ ‖mulAt c x (k+1)‖ ≤ 2*T^2 := by
  obtain ⟨x,rfl⟩ := MandelbrotArea.Periods.Ramified.root c y
  have X := h.near
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at X
  have V : ‖x‖ ≤ T*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact X.trans (mul_le_mul_of_nonneg_right (by nlinarith only [t]) (sq_nonneg _))
  refine ⟨x,rfl,V,?_⟩
  have F := h.finish 0 (Nat.zero_le _)
  rw [iterate_zero_apply,Nat.sub_zero,show ‖dyn c 0‖ = 1 by simp [dyn,orbit],mul_one] at F
  rw [Gap.after]
  linarith only [mul_le_mul_of_nonneg_left V (norm_nonneg (mulAt c (quad c x) k)),
    mul_le_mul_of_nonneg_left F (zero_le_one.trans t)]

public theorem minimum (h : Marked c y k L T) (t : 1 ≤ T) (g : Guided c n k L η)
    (u : 0 < k) (e : Excluded c δ A) (a : 2*T^2 ≤ A) (b : T*L < δ) :
    ∃ r : ℝ, L ≤ 2*r ∧ r ≤ T*L ∧
      (∀ i < k, r ≤ ‖(quad c)^[i] y‖) ∧ ∃ i < k, ‖(quad c)^[i] y‖ = r := by
  obtain ⟨i,d,m⟩ := (Finset.range k).exists_min_image (fun i ↦ ‖(quad c)^[i] y‖)
    (Finset.nonempty_range_iff.mpr u.ne')
  have l := Finset.mem_range.mp d
  have V := g.root_value (Nat.sub_pos_of_lt l) ((Nat.sub_le k i).trans g.short.le)
    (suffix_point h.root l.le)
  refine ⟨_,V,?_,fun j w ↦ m j (Finset.mem_range.mpr w),i,l,rfl⟩
  by_contra! r
  obtain ⟨x,o,w,v⟩ := h.preimage t g.pos
  apply e (Nat.succ_pos k) (w.trans_lt b)
  refine ⟨by rw [iterate_succ_apply,o,h.root],?_,v.trans a⟩
  rintro (_|j) f
  · rw [iterate_zero_apply]; linarith only [norm_nonneg x]
  rw [iterate_succ_apply,o]
  linarith only [m j (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ f)),w,r,norm_nonneg x]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
