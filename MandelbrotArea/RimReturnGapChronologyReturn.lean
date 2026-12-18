module

public import MandelbrotArea.RimReturnGapChronologyReverse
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
# A bound for the last return from any sufficiently early visit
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem before (b : 1 ≤ B) (k : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B →
      2*(j+1) ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
        ∃ i < n, n-i ≤ 2*(j+1) ∧ ‖critical i c‖ ≤ T*‖critical n c‖ := by
  obtain ⟨L,ε,v,e,H⟩ := Subperiod.retained
  let A := max (L*C) (2*(L*C)/ε)
  have a : L*C ≤ A := le_max_left _ _
  have f := (one_le_mul_of_one_le_of_one_le v k).trans a
  have u := one_pos.trans_le k
  obtain ⟨T,t,U⟩ := reverse b f
  refine ⟨T,t,?_⟩
  intro c n j s h l w
  have z := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨i,p,x,y⟩ := H s (mul_pos u z) (n:=j+1) ⟨j,Nat.lt_succ_self _,w⟩
  rw [← mul_assoc] at x
  have W : 1 ≤ A*(‖critical n c‖*‖dyn c i‖) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 2*(L*C)/ε ≤ A from le_max_right _ _) (by positivity))
    rw [div_mul_eq_mul_div,one_le_div e]
    rw [Rescaling.critical_step] at y
    linarith only [y,mul_le_mul_of_nonneg_right x (norm_nonneg (dyn c i))]
  obtain ⟨m,d,g,o⟩ := U s h (by omega : 2*(i+1) ≤ n)
    (x.trans (mul_le_mul_of_nonneg_right a z.le)) W
  exact ⟨m,d,by omega,o⟩

public theorem last (p : 0 < δ) (b : 1 ≤ B) (m : ℕ) (v : 0 < k) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ i < n, m*(n-i) ≤ n ∧ ‖critical i c‖ ≤ T*‖critical n c‖ := by
  obtain ⟨C,u,H⟩ := Subperiod.witness (2*(m+2)) b p v
  obtain ⟨T,t,U⟩ := reverse b u
  refine ⟨T,t,?_⟩
  intro c s f
  filter_upwards [H s f] with n W
  intro h r
  obtain ⟨j,l,_,w,q⟩ := W h r
  rw [show 2*(m+2)*(j+1) = m*(2*(j+1))+4*(j+1) by ring] at l
  obtain ⟨i,d,e,x⟩ := U s h (by omega) w q
  exact ⟨i,d,(Nat.mul_le_mul_left m e).trans (by omega),x⟩

public theorem last_coverage (p : 0 < δ) (b : 1 ≤ B) (m : ℕ) (v : 0 < k)
    (s : c ∉ attracting)
    (h : ∀ T : ℝ, 1 ≤ T → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
      ∀ i < n, m*(n-i) ≤ n → T*‖critical n c‖ < ‖critical i c‖) : Ample c := by
  obtain ⟨T,t,H⟩ := last p b m v
  by_contra f
  obtain ⟨n,⟨u,x,g⟩,W⟩ := ((h _ t).and_eventually (H s f)).exists
  obtain ⟨i,d,e,r⟩ := W u x
  exact (g i d e).not_ge r

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
