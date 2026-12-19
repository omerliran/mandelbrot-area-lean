module

public import MandelbrotArea.RimReturnExteriorDensity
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
# A measurable decomposition by first entry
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

@[expose] public def enter (c : ℂ) (U E : Set ℂ) :=
  {z | ∃ k : ℕ, (quad c)^[k] z ∈ E ∧ ∀ j, j < k → (quad c)^[j] z ∉ U}

@[expose] public def source (c : ℂ) (U E : Set ℂ) :=
  U ∩ quad c ⁻¹' enter c U E

public lemma step (c : ℂ) : Measurable (quad c) :=
  (continuous_iff_continuousAt.mpr fun z ↦ (quad_deriv c z).continuousAt).measurable

public lemma entered (c : ℂ) (m : MeasurableSet U) (q : MeasurableSet E) :
    MeasurableSet (enter c U E) := by
  have d : enter c U E = ⋃ k : ℕ, (quad c)^[k] ⁻¹' E ∩
      ⋂ j : ℕ, ⋂ _ : j < k, (quad c)^[j] ⁻¹' Uᶜ := by
    ext z
    simp only [enter,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_iInter,
      mem_compl_iff]
  rw [d]
  exact MeasurableSet.iUnion fun k ↦ (q.preimage ((step c).iterate k)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      m.compl.preimage ((step c).iterate j))

public lemma measured (c : ℂ) (m : MeasurableSet U) (q : MeasurableSet E) :
    MeasurableSet (source c U E) :=
  m.inter ((entered c m q).preimage (step c))

public lemma first (m : z ∈ source c U E) :
    ∃ k : ℕ, 0 < k ∧ (quad c)^[k] z ∈ E ∧ ∀ j, 0 < j → j < k → (quad c)^[j] z ∉ U := by
  obtain ⟨k,v,p⟩ := m.2
  refine ⟨k+1,Nat.succ_pos _,v,?_⟩
  rintro (_|j) y b
  · omega
  exact p j (Nat.lt_of_succ_lt_succ b)

public lemma inward (c : ℂ) (a : E ⊆ U) :
    E ∪ (enter c U E \ U) ⊆ enter c U E ∧
    quad c ⁻¹' enter c U E ⊆ source c U E ∪ (enter c U E \ U) ∧
    Disjoint E (enter c U E \ U) ∧ Disjoint (source c U E) (enter c U E \ U) := by
  refine ⟨union_subset (fun z t ↦ ⟨0,t,fun j p ↦ False.elim (Nat.not_lt_zero j p)⟩)
    sdiff_subset,?_,Set.disjoint_left.mpr fun _ e m ↦ m.2 (a e),
    Set.disjoint_left.mpr fun _ e m ↦ m.2 e.1⟩
  intro z v
  by_cases t : z ∈ U
  · exact Or.inl ⟨t,v⟩
  obtain ⟨k,b,g⟩ := v
  refine Or.inr ⟨⟨k+1,b,?_⟩,t⟩
  rintro (_|j) h
  · exact t
  exact g j (Nat.lt_of_succ_lt_succ h)

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
