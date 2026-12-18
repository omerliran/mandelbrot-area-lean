module

public import MandelbrotArea.RimReturnGapTimeRates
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
# Uniform expansion of short returns for arbitrary starting points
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma unramified (p : 0 < R) (v : (quad c)^[q] x = y)
    (h : ∀ i < q, R ≤ dist (critical i c) y) :
    Backward.Inverse c y x q R := by
  have U : Backward.Tail c y x q 0 R := by
    rw [Backward.Tail,Nat.sub_zero,v]
    exact Backward.trivial_inverse y p
  have H := U.next (Nat.zero_le q) le_rfl (fun i _ l ↦ h i l)
  rwa [Backward.Tail,Nat.sub_self,iterate_zero_apply] at H

public lemma short_inverse (s : c ∉ attracting) (t : 0 < T) (h : ¬Early c n m (2*T))
    (e : m*q < n+1) (x₀ : (quad c)^[q] x = y) (v : ‖y‖ ≤ T*‖critical n c‖) :
    Backward.Inverse c y x q (T*‖critical n c‖) := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  apply unramified (mul_pos t p) x₀
  intro i l
  by_contra! g
  apply h
  refine ⟨i,(Nat.mul_le_mul_left m l).trans_lt e,?_⟩
  rw [dist_eq_norm] at g
  linarith only [norm_le_norm_sub_add (critical i c) y,g,v]

public lemma expansion (s : c ∉ attracting) (t : 1 ≤ T) (u : 1 ≤ K)
    (h : ¬Early c n m (8*K*T)) (p : 0 < q) (e : m*q < n+1)
    (x₀ : ‖x‖ ≤ T*‖critical n c‖) (v : ‖(quad c)^[q] x‖ ≤ T*‖critical n c‖) :
    K ≤ ‖mulAt c x q‖ := by
  have d := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have J : T ≤ 4*K*T := le_mul_of_one_le_left (zero_le_one.trans t) (by linarith only [u])
  have G := short_inverse s (T:=4*K*T) (by positivity)
    (by rwa [show 2*(4*K*T) = 8*K*T by ring]) e (x:=x) rfl
    (v.trans (mul_le_mul_of_nonneg_right J d.le))
  apply le_of_mul_le_mul_right _ (show 0 < T*‖critical n c‖ by positivity)
  linarith only [G.slope p,mul_le_mul_of_nonneg_right x₀ (norm_nonneg (mulAt c x q))]

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
