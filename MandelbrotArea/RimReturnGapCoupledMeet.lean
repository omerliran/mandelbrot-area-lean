module

public import MandelbrotArea.RimReturnGapCoupledSlope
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
# Splitting a diagonal contact at an earlier common image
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ : ℝ}

/-- The branch through x is defined through the earlier-center-free
disk. It meets the parameter at a point in the specified inner disk. -/
@[expose] public def Diagonal (c x : ℂ) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (a : ℂ) (R : ℝ) (g : ℂ → ℂ), 0 < R ∧ clear c R k ∧
    (1+δ)*dist a c ≤ R ∧ Pull c R k g ∧ g c = x ∧ g a = a

public theorem shift (v : Pull c R k g) (l : j ≤ k) :
    Pull c R (k-j) (fun t ↦ (quad t)^[j] (g t)) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    have h := ih (by omega)
    rw [show k-j=k-(j+1)+1 by omega] at h
    simp only [iterate_succ_apply']
    exact h.forward

public theorem Diagonal.split (v : Diagonal c x k δ) (p : j < k) :
    ∃ (a : ℂ) (R : ℝ) (W : ℂ → ℂ), 0 < R ∧ clear c R k ∧
      (1+δ)*dist a c ≤ R ∧ Pull c R (k-j) W ∧
      W c = (quad c)^[j] x ∧ W a = critical j a := by
  obtain ⟨a,R,g,h,q,b,Y,rfl,d⟩ := v
  exact ⟨a,R,_,h,q,b,shift Y p.le,rfl,by rw [d,critical_eq]⟩

public lemma bounded_point (H : Guided c n (k+1) L η)
    (v : ‖critical j c‖ ≤ T*L) :
    ∀ x ∈ zeros c k, ‖critical j c‖^2 ≤ 4*T^2*dist x c := by
  rintro x ⟨l,u,W⟩
  have y := H.short
  have w := H.safe (show l < n by omega) W
  apply (pow_le_pow_left₀ (norm_nonneg _) v 2).trans
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg T)]

/-- A diagonal branch agrees with the matched preimage after the
critical step at some earlier visit. -/
@[expose] public def Meets (c : ℂ) (k : ℕ) (L η T δ : ℝ) : Prop :=
  ∃ x y j, Diagonal c x k δ ∧ Matched c y k L η ∧ j < k ∧
    ‖critical j c‖ ≤ T*L ∧ (quad c)^[j+1] x = (quad c)^[j+1] y

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
