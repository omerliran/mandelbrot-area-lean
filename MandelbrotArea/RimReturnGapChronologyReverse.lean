module

public import MandelbrotArea.RimReturnGapChronologyEntrance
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
# A short normalized return forces a return near the end in every dynamical plane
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

public lemma last_floor (s : c ∉ attracting) (t : Strip c n 0 R g)
    (l : j < n) (w : ‖critical j c‖ ≤ C*‖critical n c‖) :
    1 < (1 + 4*scaleCost*C^2) * (‖critical n c‖^2 * FoldScale.weight c 0 g) := by
  obtain ⟨y,⟨q,u,e⟩,D⟩ := first_root s j
  have X : y ∉ g '' Renorm.disk := by
    rintro ⟨x,m,rfl⟩
    exact t.avoids m (u.trans_lt l) e
  have Z : ‖deriv g 0‖ ≤ 4 * dist y c := by
    by_contra! v
    apply X
    apply koebe_quarter t.ana t.inj
    rw [mem_ball,t.base,show critical 0 c = c from rfl]
    linarith only [v]
  have F := D.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) w 2) (zero_le_one.trans scale_one))
  rw [mul_pow] at F
  rw [FoldScale.weight,show dyn c 0 = 1 from rfl,norm_one,← mul_div_assoc,mul_one,
    ← mul_div_assoc,lt_div_iff₀ t.positive,one_mul]
  linarith only [F,Z,sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))]

public theorem reverse (b : 1 ≤ B) (k : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B →
      2*(j+1) ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      1 ≤ C*(‖critical n c‖*‖dyn c j‖) →
        ∃ i < n, n-i ≤ 2*(j+1) ∧ ‖critical i c‖ ≤ T*‖critical n c‖ := by
  have p := one_pos.trans_le scale_one
  obtain ⟨A,a,U⟩ := entrance b k (show 1 ≤ 1+4*scaleCost*C^2 from
    le_add_of_nonneg_right (by positivity))
  refine ⟨1+A,by linarith only [a],?_⟩
  intro c n j s h l w q
  by_contra! X
  obtain ⟨g,D,Y⟩ := U s h le_rfl l w q (fun i e u ↦ (X i u (by omega)).le)
  exact (last_floor s D (by omega : j < n) w).not_ge Y

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
