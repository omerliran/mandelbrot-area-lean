module

public import MandelbrotArea.RimReturnGapDebitSum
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
# Radius of a disk lifted along the terminal orbit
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma to_strip (l : i ≤ n) (u : Expansion.Pullback c (critical n c) (n-i) R g)
    (y : g 0 = critical i c) :
    Strip c n i (‖critical n c‖+R) g ∧ ‖deriv (Chronology.terminal c n i g) 0‖ = R := by
  refine ⟨⟨⟨l,u.ana,u.inj,y,?_⟩,?_⟩,?_⟩
  · intro w a
    rw [u.solves _ a]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.pos.le]
    exact add_lt_add_right (mul_lt_of_lt_one_right u.pos (mem_ball_zero_iff.mp a)) _
  · intro z m w e h
    rw [Chronology.terminal,comp_apply,comp_apply,u.solves z m,u.solves w e] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr u.pos.ne') (add_left_cancel h)
  rw [Chronology.terminal,deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
    (u.ana _ origin).differentiableAt,(state c _ _).2.deriv,norm_mul]
  exact u.slope origin

public theorem disk_bound (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j i : ℕ} {R : ℝ}, c ∉ attracting → Shielded c n B →
      j < n-i → ‖critical j c‖ ≤ C*‖critical n c‖ →
      Backward.Inverse c (critical n c) (critical i c) (n-i) R → R ≤ T*‖critical n c‖ := by
  obtain ⟨T,t,H⟩ := chart b a
  refine ⟨T,t,?_⟩
  rintro c n j i R s h l v ⟨g,u,y⟩
  obtain ⟨W,Z⟩ := to_strip (by omega) u y
  rw [← Z]
  exact H s h l v W

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
