module

public import MandelbrotArea.RimReturnExteriorRoom
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# Two common punctures from consecutive pullbacks of a deep return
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

public structure Roots (c x y : ℂ) (K : ℝ) (n : ℕ) : Prop where
  first : (quad c)^[n] x = 0
  second : (quad c)^[n+(n+1)] y = 0
  short : dist x c ≤ 8*K*‖critical n c‖^2
  pins : Pins c x y (40*K^2) (‖critical n c‖^2)

namespace Room
variable (H₁ : Room c n K r T)
include H₁

public lemma first :
    ∃ x : ℂ, dist x c < 8*K*‖critical n c‖^2 ∧ (quad c)^[n] x = 0 := by
  have k := H₁.scale.one
  have w : 1 ≤ K*(‖dyn c n‖*‖critical n c‖) := by
    rw [H₁.scale.dyn]; exact H₁.scale.lower
  have p := norm_pos_iff.mpr H₁.scale.nz
  apply H₁.lift
  · apply le_trans _ H₁.large
    exact mul_le_mul_of_nonneg_right (by nlinarith only [k]) (sq_nonneg _)
  rw [dist_zero_left]
  linarith only [p,mul_le_mul_of_nonneg_right w p.le]

public lemma further (u : ‖z‖ ≤ 4*K*‖critical n c‖) :
    ∃ y : ℂ, dist y c < 32*K^2*‖critical n c‖^2 ∧ (quad c)^[n] y = z := by
  have k := H₁.scale.one
  have w : 1 ≤ K*(‖dyn c n‖*‖critical n c‖) := by
    rw [H₁.scale.dyn]; exact H₁.scale.lower
  have p := norm_pos_iff.mpr H₁.scale.nz
  have m := mul_le_mul_of_nonneg_right k p.le
  have a := zero_lt_one.trans_le k
  apply H₁.lift H₁.large
  rw [dist_eq_norm]
  linarith only [p,m,u,norm_sub_le z (critical n c),
    mul_le_mul_of_nonneg_right w (mul_pos a p).le]

public theorem roots : ∃ x y : ℂ, Roots c x y K n := by
  obtain ⟨x,t,v⟩ := H₁.first
  obtain ⟨z,q⟩ := IsAlgClosed.exists_pow_nat_eq (x-c) (by decide : 0 < (2:ℕ))
  have g : ‖z‖^2 = dist x c := by rw [dist_eq_norm,← q,norm_pow]
  have one := H₁.scale.one
  have k := zero_lt_one.trans_le one
  have u : ‖z‖ ≤ 4*K*‖critical n c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [g]
    exact t.le.trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [one]) (sq_nonneg _))
  obtain ⟨y,s,o⟩ := H₁.further u
  have j : y ≠ x := by
    rintro rfl
    have i : z = 0 := o.symm.trans v
    rw [i,zero_pow (by decide)] at q
    have c₁ := sub_eq_zero.mp q.symm
    rw [c₁,← critical_eq] at v
    exact H₁.scale.nz v
  have p : 8*K ≤ 32*K^2 := by nlinarith only [one]
  have D := H₁.upper (t.le.trans ((mul_le_mul_of_nonneg_right p (sq_nonneg _)).trans
    H₁.large)) (s.le.trans H₁.large)
  rw [o,v,dist_zero_right] at D
  refine ⟨x,y,v,?_,t.le,j,by nlinarith only [one],?_,?_⟩
  · rw [show n+(n+1) = n+1+n by omega,iterate_add_apply,o,iterate_succ_apply,
      quad,q,sub_add_cancel,v]
  · rw [dist_comm,← g,pow_two]
    have w := mul_le_mul_of_nonneg_left (H₁.scale.dyn.trans_le H₁.scale.upper) k.le
    linarith only [mul_le_mul u D (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right w (dist_nonneg (x:=y) (y:=x)),
      mul_nonneg (sq_nonneg K) (dist_nonneg (x:=y) (y:=x))]
  linarith only [dist_triangle_right y x c,s,t,
    mul_le_mul_of_nonneg_right (by nlinarith only [one] : K ≤ K^2)
      (sq_nonneg ‖critical n c‖)]

end Room

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
