module

public import MandelbrotArea.RimReturnGapSubperiodShort
public import MandelbrotArea.PeriodCosts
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
# A short prefix carrying a nontrivial fraction of the derivative scale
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
namespace Subperiod
open Rescaling Rescaling.Span Rescaling.VisitsAtScale PhaseTube
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem witness (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j : ℕ, m*(j+1) ≤ n+1 ∧ j < n ∧ ‖critical j c‖ ≤ C*‖critical n c‖ ∧
          1 ≤ C*(‖critical n c‖*‖dyn c j‖) := by
  obtain ⟨L,ε,t,p,F⟩ := short m u d v
  let C := max L (2*L/ε)
  have b : L ≤ C := le_max_left _ _
  refine ⟨C,t.trans b,?_⟩
  intro c s f
  filter_upwards [F s f] with n H
  intro h g
  obtain ⟨j,l,e,r,q⟩ := H h g
  refine ⟨j,l,e,r.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)),?_⟩
  rw [Rescaling.critical_step] at q
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*L/ε ≤ C from le_max_right _ _)
    (by positivity : 0 ≤ ‖critical n c‖*‖dyn c j‖))
  rw [div_mul_eq_mul_div,one_le_div p]
  linarith only [q,mul_le_mul_of_nonneg_right r (norm_nonneg (dyn c j))]

public theorem window (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (∀ j < n, m*(j+1) ≤ n+1 →
          C*‖critical n c‖ < ‖critical j c‖ ∨ C*(‖critical n c‖*‖dyn c j‖) < 1) →
        proximity c (n-1) < (1+δ)*proximity c (k*(n+1)-1) := by
  obtain ⟨C,t,H⟩ := witness m u d v
  refine ⟨C,t,?_⟩
  intro c s f
  filter_upwards [H s f] with n F
  intro h g
  by_contra! a
  obtain ⟨j,l,e,w,q⟩ := F h a
  exact (g j e l).elim w.not_gt q.not_gt

public theorem coverage (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k)
    (s : c ∉ attracting)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
      ∀ j < n, m*(j+1) ≤ n+1 →
        C*‖critical n c‖ < ‖critical j c‖ ∨ C*(‖critical n c‖*‖dyn c j‖) < 1) : Ample c := by
  obtain ⟨C,t,H⟩ := window m u d v
  by_contra f
  obtain ⟨n,⟨b,e,g⟩,F⟩ := ((h C t).and_eventually (H s f)).exists
  exact (F b g).not_ge e

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
