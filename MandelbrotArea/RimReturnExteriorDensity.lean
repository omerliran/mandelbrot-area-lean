module

public import MandelbrotArea.RimReturnExteriorIntegrate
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
# Uniform control of mass returning from the outer half of a nice set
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

namespace Couple
variable (s : Couple c r ε U)
include s

public lemma member (p : 0 < k) (m : z ∈ U) (b : r/2 ≤ ‖z‖) (a : (quad c)^[k] z ∈ U)
    (v : ∀ j, 0 < j → j < k → (quad c)^[j] z ∉ U) (e : (quad c)^[k] z ∈ E) :
    z ∈ Domains.target c r U E := by
  obtain ⟨ψ,t,y,f,g⟩ := s.branches p m b a v
  have h : Branch c r U k ψ := ⟨s.nice,p,t,f,g⟩
  exact mem_iUnion.mpr (Domains.represents h ⟨_,a,y⟩ e)

/-- Quantitative absolute continuity of the first return from the outer half of
the nice set. Both hypotheses on the weight and the norm on the right concern
only the outer ring. There is no dependence on the shape of the boundary or
the number of inverse branches. -/
public theorem density (q : MeasurableSet E) (a : E ⊆ U)
    (i : IntegrableOn F (ringSet r U)) (h : AnalyticOnNhd ℂ F (ringSet r U))
    (v : ∀ z ∈ S, z ∈ U ∧ r/2 ≤ ‖z‖ ∧ ∃ k : ℕ, 0 < k ∧ (quad c)^[k] z ∈ E ∧
      ∀ j, 0 < j → j < k → (quad c)^[j] z ∉ U) :
    r^2*(∫ z in S, ‖F z‖) ≤ 262144*volume.real E*(∫ y in ringSet r U, ‖F y‖) := by
  have b : S ⊆ Domains.target c r U E := by
    intro z m
    obtain ⟨d,t,k,p,e,g⟩ := v z m
    exact s.member p d t (a e) g e
  apply le_trans _ (Domains.density c q a i h)
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (i.mono_set (Domains.target_subset c r a)).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ m ↦ b m)) (sq_nonneg _)

end Couple

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
