module

public import MandelbrotArea.RimReturnExteriorNormalize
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
# Uniform doubling of the scaled transfer on every large fixed disk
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

@[expose] public def annular (F : ℂ → ℂ) (R : ℝ) :=
  ∫ z in QuadTransfer.Bands.zone 1 R, ‖F z‖

public theorem shell (k : 1 ≤ K) :
    ∃ W : ℝ, 8 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c : ℂ} {n : ℕ} {F ℋ : ℂ → ℂ} {X₀ T : ℝ} {a v : ℂ},
      ‖c‖ ≤ 2 → 0 < n → Scale c n ‖critical n c‖ K → Contacts.Deep c n L →
      Test.Budget c 0 F X₀ → 2*R ≤ T → Test.View (critical n c) 0 F ℋ a v T →
      3*annular (field a v ℋ) R ≤ 8*annular (field a v ℋ) ((1-slack)*R) + 4*X₀ := by
  obtain ⟨W,w,g⟩ := couple k (show 0 < slack by unfold slack;norm_num)
    (by unfold slack;norm_num)
  refine ⟨W+32*K^3+8*K,?_,?_⟩
  · linarith only [w,k,one_le_pow₀ k (n:=3)]
  intro R p
  have o : W ≤ R := by linarith only [p,k,one_le_pow₀ k (n:=3)]
  have x : 32*K^3 ≤ R := by linarith only [p,w,k]
  have y : 8*K ≤ R := by linarith only [p,w,one_le_pow₀ k (n:=3)]
  obtain ⟨L,l,t⟩ := g _ o
  refine ⟨max L (1000*R),l.trans (le_max_left _ _),?_⟩
  intro c n F ℋ X₀ T a v e j s d b u h
  obtain ⟨U,q⟩ := t j s (Powers.weaker d (le_max_left _ _))
  have f := Powers.weaker d (le_max_right _ _)
  obtain ⟨ρ,m⟩ := room s x f
  have a₀ := norm_pos_iff.mpr s.nz
  have a₁ : R*‖critical n c‖ ≤ 1 := by
    have b₀ := f 0 j
    rw [show critical 0 c = c by rfl] at b₀
    linarith only [b₀,e]
  have a₂ : U ⊆ ball (0:ℂ) 4 :=
    q.nice.outer.trans (ball_subset_ball (by linarith only [a₁]))
  have a₃ : AnalyticOnNhd ℂ F (ringSet (R*‖critical n c‖) U) := by
    apply (physical s.nz h).mono
    rw [zone_round]
    exact fun _ z ↦ ⟨ball_subset_ball
      (by linarith only [mul_le_mul_of_nonneg_right u a₀.le]) (q.nice.outer z.1),
      fun t ↦ z.2 (closedBall_subset_closedBall (by
        linarith only [mul_le_mul_of_nonneg_right y a₀.le,
          mul_le_mul_of_nonneg_right k a₀.le,a₀]) t)⟩
  have a₄ : (1+2*K)*‖critical n c‖ < R*‖critical n c‖/2 := by
    linarith only [mul_le_mul_of_nonneg_right y a₀.le,
      mul_le_mul_of_nonneg_right k a₀.le,a₀]
  have z := doubling e b q a₂ a₃ m a₄ le_rfl
  rw [slice,← mul_assoc (1-slack),normalized s.nz h (by linarith only [u,w,o] : R ≤ T),
    normalized s.nz h (by unfold slack;linarith only [u,w,o] : (1-slack)*R ≤ T)] at z
  exact z

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
