module

public import MandelbrotArea.RimReturnGapChronologyShort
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
# A first entrance across the final interval supplies a large terminal chart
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

public lemma passes (s : c ∉ attracting) (q : 0 < d) (l : i ≤ n)
    (u : ∀ j, i ≤ j → j < n → ‖critical n c‖+d ≤ ‖critical j c‖) :
    ∃ g, Strip c n i (‖critical n c‖+d) g ∧
      d ≤ ‖deriv (terminal c n i g) 0‖ * Gap.price := by
  have z := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have M : (quad c)^[n-i] (critical i c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  have E (j) (v : j < n-i) :
      ‖critical n c‖+d ≤ ‖(quad c)^[j] (critical i c)‖ ∧
      d ≤ dist ((quad c)^[j] (critical i c)) (critical n c) := by
    rw [critical_eq i,← iterate_add_apply,← critical_eq]
    have x := u (j+i) (by omega) (by omega)
    refine ⟨x,?_⟩
    rw [dist_eq_norm]
    linarith only [x,norm_sub_norm_le (critical (j+i) c) (critical n c)]
  obtain ⟨g,H,_,x,y⟩ := inverse_size (no_short_of_out s (n-i)) q (add_pos z q)
    (by linarith only [z,q]) M E
  have X : Strip c n i (‖critical n c‖+d) g := by
    refine ⟨⟨l,H.sheet.ana,H.sheet.inj,x,?_⟩,H.injects⟩
    intro w a
    have L := mem_ball.mp (H.target _ a)
    rw [dist_eq_norm] at L
    linarith only [L,norm_sub_norm_le ((quad c)^[n-i] (g w)) (critical n c)]
  refine ⟨g,X,?_⟩
  rw [terminal,deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
    (H.sheet.ana _ origin).differentiableAt,x,(state c _ _).2.deriv,norm_mul]
  exact y

public lemma passage_cost (s : c ∉ attracting) (q : 0 < T) (l : i ≤ n)
    (u : ∀ j, i ≤ j → j < n → (1+T)*‖critical n c‖ ≤ ‖critical j c‖) :
    ∃ g, Strip c n i (‖critical n c‖+T*‖critical n c‖) g ∧
      T*(‖critical n c‖^2*FoldScale.weight c i g) ≤ ‖critical n c‖*‖dyn c n‖*Gap.price := by
  have z := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨g,U,W⟩ := passes s (mul_pos q z) l (by
    intro j a b
    simpa only [add_mul,one_mul] using u j a b)
  refine ⟨g,U,?_⟩
  rw [← U.final_slope]
  linarith only [mul_le_mul_of_nonneg_right W
    (mul_nonneg z.le (weight_nonneg c i g))]

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
