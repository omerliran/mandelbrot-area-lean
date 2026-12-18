module

public import MandelbrotArea.RimReturnGapTimeFree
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
# Derivative bounds and disjoint time intervals from terminal inverses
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

variable {P : ℕ → Prop}

public lemma absent (h : ¬Often P c B Early) (t : 1 ≤ T) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, P n → Shielded c n B → ¬Early c n m T := by
  have H : ¬∀ m : ℕ, 0 < m → ∃ᶠ n in atTop, P n ∧ Shielded c n B ∧ Early c n m T :=
    fun g ↦ h ⟨T,t,g⟩
  rw [not_forall] at H
  obtain ⟨m,e⟩ := H
  obtain ⟨u,p⟩ := not_imp.mp e
  exact ⟨m,u,(not_frequently.mp p).mono (fun _ x y z w ↦ x ⟨y,z,w⟩)⟩

public lemma terminal_speed (s : c ∉ attracting) (t : 0 < T)
    (h : ¬Early c n m (2*T)) (u : i < j) (e : m*(j-i) < n+1)
    (y : ‖critical j c‖ ≤ T*‖critical n c‖) :
    T*‖critical n c‖ * FoldScale.rate c i ≤ ‖dyn c j‖ := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have r := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have F : T*‖critical n c‖*‖dyn c (i+1)‖ ≤ 4*‖critical i c‖^2*‖dyn c j‖ := by
    by_contra! d
    obtain ⟨a,w,g,x,z⟩ := pair (mul_pos t p) u d
    apply h
    refine ⟨a,(Nat.mul_le_mul_left m w).trans_lt e,?_⟩
    have C := z.interior
    rw [dist_eq_norm] at C
    linarith only [norm_le_norm_sub_add (critical a c) (critical j c),C,y]
  rw [Rescaling.critical_step] at F
  rw [FoldScale.rate,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ r
  linarith only [F]

public lemma intervals (s : c ∉ attracting) (b : 1 ≤ B) (t : 1 ≤ T)
    (h : ¬Often P c B Early) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, P n → Shielded c n B → ¬Neighbors c n m T := by
  have H : ¬∀ m : ℕ, 0 < m → ∃ᶠ n in atTop, P n ∧ Shielded c n B ∧ Neighbors c n m T :=
    fun g ↦ h (Often.early ⟨T,t,g⟩ s b)
  rw [not_forall] at H
  obtain ⟨m,e⟩ := H
  obtain ⟨u,p⟩ := not_imp.mp e
  exact ⟨m,u,(not_frequently.mp p).mono (fun _ x y z w ↦ x ⟨y,z,w⟩)⟩

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
