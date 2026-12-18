module

public import MandelbrotArea.RimReturnGapFoldPower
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
# Uniform bounds on the reflected weights for shielded returns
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
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem uniform (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → Shielded c n B →
      (∀ i < n, ‖critical n c‖^2*rate c i ≤ A) ∧ ‖critical n c‖*‖dyn c n‖ ≤ A := by
  have p := one_pos.trans_le b
  obtain ⟨C,t,H⟩ := PhaseTube.derivative b 1 (le_refl (1:ℝ)) (one_div_pos.mpr p)
    ((one_div_le_one_div_of_le one_pos b).trans_eq (by norm_num))
  refine ⟨max C (256*scaleCost*B^2),t.trans (le_max_left _ _),?_⟩
  intro c n s h
  have u := norm_pos_iff.mpr (LocalSize.no_zero s n)
  constructor
  · intro i L
    have P := PhaseHull.standard s b h
    have O : c ∈ PhaseTube.region c n 1 (1/B) (‖critical n c‖^2) := by
      refine ⟨by rw [dist_self];positivity,?_⟩
      rintro y ⟨j,k,e⟩
      rw [dist_comm,one_div,inv_mul_le_iff₀ p]
      exact h j k.le y e
    have G := H P s L O O (fun _ a _ ↦ a)
    rw [speed,norm_div,(state c c i).2.deriv,← critical_eq] at G
    change ‖critical n c‖^2*(‖dyn c i‖/‖critical i c‖) ≤ C at G
    apply le_trans _ (le_max_left _ _)
    unfold rate
    rw [show ‖dyn c i‖/(2*‖critical i c‖) = (‖dyn c i‖/‖critical i c‖)/2 by ring]
    linarith only [G,t]
  apply le_trans _ (le_max_right _ _)
  have G := shielded_slope s b h
  rw [Rescaling.critical_step] at G
  linarith only [G,mul_nonneg u.le (norm_nonneg (dyn c n))]

public lemma initial (s : c ∉ attracting) (t : 0 < T) (n : ℕ) :
    ‖critical n c‖^2*(‖dyn c n‖/(T*‖critical n c‖)) =
    (‖critical n c‖*‖dyn c n‖)/T := by
  have u := norm_pos_iff.mpr (LocalSize.no_zero s n)
  field_simp

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
