module

public import MandelbrotArea.RimReturnExteriorShell
import Mathlib.Analysis.Complex.AbsMax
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
# Iteration of the mass inequality on a finite list of radii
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
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

public lemma annular_pos (G : ℂ → ℂ) (R : ℝ) : 0 ≤ annular G R :=
  integral_nonneg fun _ ↦ norm_nonneg _

public lemma interval : 1/2 ≤ 1-slack ∧ 1-slack < 1 := by
  unfold slack
  norm_num

public theorem chain (k : 1 ≤ K) (N : ℕ) :
    ∃ W : ℝ, 8 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c : ℂ} {n : ℕ} {F ℋ : ℂ → ℂ} {X₀ T : ℝ} {a v : ℂ},
      ‖c‖ ≤ 2 → 0 < n → Scale c n ‖critical n c‖ K → Contacts.Deep c n L →
      Test.Budget c 0 F X₀ → 2*R ≤ T → Test.View (critical n c) 0 F ℋ a v T → 0 ≤ X₀ →
      annular (field a v ℋ) R + X₀ ≤
        4^N*(annular (field a v ℋ) ((1-slack)^N*R) + X₀) := by
  induction N with
  | zero =>
    refine ⟨8,le_rfl,fun R _ ↦ ⟨6000,le_rfl,?_⟩⟩
    intros
    simp only [pow_zero,one_mul,le_refl]
  | succ N ih =>
    obtain ⟨W,w,y⟩ := shell k
    obtain ⟨V,v,t⟩ := ih
    refine ⟨max W (2*V),w.trans (le_max_left _ _),?_⟩
    intro R p
    have j := (le_max_left _ _).trans p
    have u : 0 < R := by linarith only [j,w]
    have z : V ≤ (1-slack)*R := by
      linarith only [(le_max_right _ _).trans p,mul_le_mul_of_nonneg_right interval.1 u.le]
    obtain ⟨L,l,h⟩ := y _ j
    obtain ⟨M,_,g⟩ := t _ z
    refine ⟨max L M,l.trans (le_max_left _ _),?_⟩
    intro c n F ℋ X₀ T a b e i s d a₁ a₂ a₃ x
    have t₁ := h e i s (Powers.weaker d (le_max_left _ _)) a₁ a₂ a₃
    have m : 2*((1-slack)*R) ≤ T := by
      linarith only [a₂,mul_le_mul_of_nonneg_right interval.2.le u.le]
    have t₂ := g e i s (Powers.weaker d (le_max_right _ _)) a₁ m a₃ x
    rw [pow_succ (1-slack),mul_assoc ((1-slack)^N),pow_succ (4:ℝ)]
    linarith only [t₁,t₂,annular_pos (field a b ℋ) ((1-slack)*R),x]

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
