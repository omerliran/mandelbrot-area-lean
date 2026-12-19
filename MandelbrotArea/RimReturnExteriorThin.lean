module

public import MandelbrotArea.RimReturnExteriorCouple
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
# Control in a wide collar via two-sided omitted-value distortion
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

public structure Collar (c : ℂ) (r ε R : ℝ) (V : Set ℂ) : Prop where
  pos : 0 < r
  error : 0 < ε
  small : ε ≤ 1/10
  wide : 1024*r ≤ R
  gap : 512*r ≤ ε/100*R
  nice : Nice c (256*r) V
  lift : ∀ {z : ℂ} {k : ℕ}, Periods.Backward.Clear c z k (r/2) →
    ‖(quad c)^[k] z‖ ≤ 2*r → ∃ ψ, CentralInverse c k R ψ ∧ ψ ((quad c)^[k] z) = z

namespace Collar
variable (H₁ : Collar c r ε R V)
include H₁

public lemma core : ball (0:ℂ) (2*r) ⊆ V :=
  (ball_subset_ball (by linarith only [H₁.pos] : 2*r ≤ 256*r)).trans H₁.nice.inner

public lemma spans : V ⊆ ball 0 R :=
  H₁.nice.outer.trans (ball_subset_ball (by linarith only [H₁.pos,H₁.wide]))

public lemma ratio (h : CentralInverse c k R ψ) (j : 0 < k) (m : x ∈ V) :
    ‖ψ x‖ ≤ (1+ε/4)*‖ψ 0‖ ∧ ‖ψ 0‖ ≤ (1+ε/4)*‖ψ x‖ := by
  let g := fun z ↦ ψ ((R:ℂ)*z)
  have y : 0 ∉ g '' disk := by
    rintro ⟨z,b,e⟩
    have p : (R:ℂ)*z ∈ ball (0:ℂ) R := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.pos.le]
      exact mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.mp b)
    exact h.disjoint p j e
  have a : ‖x/(R:ℂ)‖ ≤ ε/100 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,div_le_iff₀ h.pos]
    linarith only [H₁.gap,mem_ball_zero_iff.mp (H₁.nice.outer m)]
  have t : ε/100 < 1 := by linarith only [H₁.small]
  have b := a.trans_lt t
  have w : stretch ‖x/(R:ℂ)‖ ≤ 1+ε/4 := by
    apply (stretch_mono (norm_nonneg _) a t).trans
    unfold stretch
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr t))]
    have p := H₁.error
    linarith only [p,pow_pos p 3,mul_le_mul_of_nonneg_right H₁.small p.le]
  have u := ((sheet h).outside y b).trans (mul_le_mul_of_nonneg_right w dist_nonneg)
  have v := ((sheet h).opposite y b).trans (mul_le_mul_of_nonneg_right w dist_nonneg)
  simpa only [mul_zero,dist_zero_right,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')]
    using And.intro u v

public lemma narrow (h : CentralInverse c k R ψ) (j : 0 < k) (a : x ∈ V) (b : y ∈ V) :
    ‖ψ x‖ ≤ (1+ε)*‖ψ y‖ := by
  have p := H₁.error
  apply (H₁.ratio h j a).1.trans
  apply (mul_le_mul_of_nonneg_left (H₁.ratio h j b).2 (by positivity : 0 ≤ 1+ε/4)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [p,H₁.small]) (norm_nonneg _)

end Collar

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
