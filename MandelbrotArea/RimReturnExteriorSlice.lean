module

public import MandelbrotArea.RimReturnExteriorGap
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
# The central source lies in the smaller annulus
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

@[expose] public def slice (r d : ℝ) := ball (0:ℂ) ((1-slack)*r) \ closedBall 0 d

public lemma within (s : Couple c r slack U) :
    ball (0:ℂ) ((1-slack)*r) ⊆ U :=
  (ball_subset_ball (by unfold slack;linarith only [s.nice.pos])).trans s.nice.inner

public lemma split (s : Couple c r slack U) (d : ℝ) :
    U \ closedBall 0 d ⊆ rim U r ∪ slice r d ∧ Disjoint (rim U r) (slice r d) ∧
    slice r d ⊆ U := by
  refine ⟨?_,Set.disjoint_left.mpr fun _ v w ↦ v.2 w.1,sdiff_subset.trans (within s)⟩
  intro z m
  by_cases t : z ∈ ball (0:ℂ) ((1-slack)*r)
  · exact Or.inr ⟨t,m.2⟩
  exact Or.inl ⟨m.1,t⟩

public lemma outside (i : IntegrableOn F U) (s : Couple c r slack U) (d : ℝ) :
    (∫ z in U \ closedBall 0 d, ‖F z‖) ≤
      (∫ z in rim U r, ‖F z‖) + (∫ z in slice r d, ‖F z‖) := by
  obtain ⟨v,m,t⟩ := split s d
  have h : rim U r ⊆ U := sdiff_subset
  have w : MeasurableSet (slice r d) := measurableSet_ball.diff measurableSet_closedBall
  rw [← setIntegral_union m w (i.mono_set h).norm (i.mono_set t).norm]
  exact setIntegral_mono_set (i.mono_set (union_subset h t)).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ m ↦ v m)

public lemma inside (i : IntegrableOn F U) (s : Couple c r slack U)
    (l : source c U (rim U r) ⊆ U \ closedBall 0 d) :
    (∫ z in source c U (rim U r), ‖F z‖) ≤ (∫ z in slice r d, ‖F z‖) +
      (∫ z in source c U (rim U r) \ ball 0 (r/2), ‖F z‖) := by
  let V := source c U (rim U r)
  have q : V ⊆ U := inter_subset_left
  have t : V ∩ ball 0 (r/2) ⊆ slice r d :=
    fun _ a ↦ ⟨ball_subset_ball (half s.nice.pos.le) a.2,(l a.1).2⟩
  have w := (measured c s.nice.opened.measurableSet
    (measurable s.nice.opened.measurableSet r)).diff
      (show MeasurableSet (ball (0:ℂ) (r/2)) from measurableSet_ball)
  have u : Disjoint (V ∩ ball 0 (r/2)) (V \ ball 0 (r/2)) :=
    Set.disjoint_left.mpr fun _ p b ↦ b.2 p.2
  have b := setIntegral_union u w ((i.mono_set q).mono_set inter_subset_left).norm
    ((i.mono_set q).mono_set sdiff_subset).norm
  rw [Set.inter_union_sdiff] at b
  rw [b]
  exact add_le_add_left (setIntegral_mono_set (i.mono_set (split s d).2.2).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ m ↦ t m)) _

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
