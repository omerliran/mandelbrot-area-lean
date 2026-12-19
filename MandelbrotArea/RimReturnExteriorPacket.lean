module

public import MandelbrotArea.RimReturnExteriorRelative
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Normalizing a polynomial approximation by its coefficient norm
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

open Test.Flight.Jet
variable {N : ℕ} {b₁ : Fin (N+1) → ℂ} {P : ℝ}

public lemma normalized_error (h : Test.View u 0 F ℋ a v T)
    (d : ∀ z ∈ ball (0:ℂ) P, ‖ℋ z-poly b₁ z‖ ≤ ‖b₁‖/P*‖z‖^(N+1))
    (l : P ≤ T) (q : ‖x‖*‖b₁‖ = 1) (m : z ∈ QuadTransfer.Bands.zone 1 P) :
    ‖u^2*(x*F (u*z)) - series (x*a) (x*v) (x • b₁) z‖ ≤ 1/P*‖z‖^(N+1) := by
  have e := h.formula _ (zone_mono le_rfl l m)
  rw [mul_zero,sub_zero] at e
  have i : poly (x • b₁) z = x*poly b₁ z := by
    simp only [poly,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [mul_left_comm,e,series,i,show x*(2*a/z^2+v/z+ℋ z) -
    (2*(x*a)/z^2+x*v/z+x*poly b₁ z) = x*(ℋ z-poly b₁ z) by ring,norm_mul]
  apply (mul_le_mul_of_nonneg_left (d z (mem_ball_zero_iff.mpr m.2)) (norm_nonneg x)).trans
  rw [← mul_assoc,← mul_div_assoc,q]

public lemma packet (k : 1 ≤ K) (p : 0 ≤ X₀) (r : 1 ≤ P) (l : P ≤ T)
    (e : ‖c‖ ≤ 2) (j : 0 < n) (s : Scale c n ‖critical n c‖ K)
    (d : Contacts.Deep c n (1000*P)) (g : Test.Budget c 0 F X₀)
    (h : Test.View (critical n c) 0 F ℋ a v T) (a₀ : ‖a‖ ≤ 2) (v₀ : ‖v‖ ≤ 2)
    (y : 1 ≤ 2*K*‖b₁‖)
    (t : ∀ z ∈ ball (0:ℂ) P, ‖ℋ z-poly b₁ z‖ ≤ ‖b₁‖/P*‖z‖^(N+1)) :
    ∃ w : Test.Flight.Jet.Packet K (2*K*X₀) (4*K) N, w.R = P := by
  have i := one_pos.trans_le k
  have o := pos_of_mul_pos_right (one_pos.trans_le y) (by positivity : 0 ≤ 2*K)
  let x := (↑‖b₁‖:ℂ)⁻¹
  have q : ‖x‖*‖b₁‖ = 1 := by
    unfold x
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg o.le,inv_mul_cancel₀ o.ne']
  have m : ‖x‖ ≤ 2*K := (mul_le_mul_iff_left₀ o).mp (q.trans_le y)
  have f {z : ℂ} (l : ‖z‖ ≤ 2) : ‖x*z‖ ≤ 4*K := by
    rw [norm_mul]
    linarith only [mul_le_mul m l (norm_nonneg _) (by positivity)]
  refine ⟨⟨c,n,P,_,x*a,x*v,x • b₁,e,j,s,d,r,
    (multiply g x).increase (mul_le_mul_of_nonneg_right m p),f a₀,f v₀,
    by rw [norm_smul,q],?_⟩,rfl⟩
  intro z u
  exact (normalized_error h t l q u).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [k]) (by linarith only [r])) (by positivity))

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
