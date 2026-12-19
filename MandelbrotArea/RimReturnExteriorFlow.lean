module

public import MandelbrotArea.RimReturnExteriorEntry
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
# A one-step mass inequality for every measurable target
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

@[expose] public def mass (F : ℂ → ℂ) (E : Set ℂ) := ∫ z in ball 0 4 ∩ E, ‖F z‖

public lemma mono (i : IntegrableOn F (ball 0 4)) (a : E ⊆ S) :
    mass F E ≤ mass F S :=
  setIntegral_mono_set (i.mono_set inter_subset_left).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ m ↦ ⟨m.1,a m.2⟩)

public lemma add (i : IntegrableOn F (ball 0 4)) (m : MeasurableSet E) (d : Disjoint S E) :
    mass F (S ∪ E) = mass F S + mass F E := by
  unfold mass
  rw [inter_union_distrib_left]
  exact setIntegral_union (d.mono inter_subset_right inter_subset_right)
    (measurableSet_ball.inter m) (i.mono_set inter_subset_left).norm
    (i.mono_set inter_subset_left).norm

public lemma exact_mass (m : E ⊆ ball (0:ℂ) 4) :
    mass F E = ∫ z in E, ‖F z‖ := by
  rw [mass,inter_eq_right.mpr m]

public lemma pull (e : ‖c‖ ≤ 2) (b : QuadTransfer.Bands.Test.Budget c 0 F X₀) (q : MeasurableSet S) :
    mass F S ≤ mass F (quad c ⁻¹' S) + X₀ := by
  obtain ⟨G,i,s,k⟩ := b.transfer
  have v := q.preimage (step c)
  have d := b.integrable.norm.indicator q
  have h : (∫ z in ball 0 4, S.indicator (fun z ↦ ‖F z‖) z - ‖G z‖) ≤
      ∫ z in ball 0 4, (quad c ⁻¹' S).indicator (fun z ↦ ‖F z‖) z := by
    refine Pushforward.compare e (d.sub i.norm) (b.integrable.norm.indicator v)
      (fun z ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) ?_
    filter_upwards [s] with z t
    simp only [zero_mul,sub_zero] at t
    have w : quad c (-z) = quad c z := by rw [quad,quad,neg_sq]
    by_cases a : quad c z ∈ S
    · rw [indicator_of_mem a,indicator_of_mem (show z ∈ quad c ⁻¹' S from a),
        indicator_of_mem (show -z ∈ quad c ⁻¹' S by rwa [mem_preimage,w])]
      exact (mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (norm_nonneg _)).trans
        (by rw [← norm_mul,← t]; exact norm_add_le _ _)
    rw [indicator_of_notMem a,indicator_of_notMem (show z ∉ quad c ⁻¹' S from a),
      indicator_of_notMem (show -z ∉ quad c ⁻¹' S by rwa [mem_preimage,w]),zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (sub_nonpos.mpr (norm_nonneg _))
  rw [integral_sub d i.norm,setIntegral_indicator q,setIntegral_indicator v] at h
  unfold mass
  linarith only [h,k]

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
