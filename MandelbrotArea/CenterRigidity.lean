module

public import MandelbrotArea.BridgeLift
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Two endpoints joined by such a family coincide. Iterating the
lift never changes either endpoint. Convergence toward the first one
therefore forces the second to agree with it.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a b z w : ℂ} {n i j : ℕ} {r : ℝ} {H G : ℕ → ℂ × ℂ → ℂ}

namespace Bridge
variable (h : Bridge a b z n r H)
include h

public theorem sequence : ∃ F, Lifts a n r F ∧ ∀ j, F j 0 z = b := by
  let X := {G // Bridge a b z n r G}
  let step : X → X := fun x ↦
    ⟨Classical.choose x.property.successor,x.property.lift (Classical.choose_spec x.property.successor)⟩
  let W := fun j : ℕ ↦ step^[j] (⟨H,h⟩ : X)
  have v (j : ℕ) := (W j).property
  have s (j : ℕ) : Successor n r (W j).val (W (j+1)).val := by
    unfold W
    rw [iterate_succ_apply']
    exact Classical.choose_spec (W j).property.successor
  let F := fun j i (t : ℂ) ↦ (W j).val i (t,1)
  refine ⟨F,⟨h.pos,h.closed,h.first,fun j i p ↦ (v j).start i p _ one_mem_two,
    fun j t ht ↦ (v j).zero (t,1) ⟨ht,one_mem_two⟩,
    fun j i p ↦ slice ((v j).ana _ p) one_mem_two,
    fun j i p t ht ↦ (v j).bound i p (t,1) ⟨ht,one_mem_two⟩,?_⟩,
    fun j ↦ (v j).finish 0 (Nat.zero_le _) _ one_mem_two⟩
  intro j i hi t ht
  exact (sub_add_cancel _ ((W j).val 0 (t,1))).symm.trans
    (congrArg (· + (W j).val 0 (t,1)) ((s j).sq i hi (t,1) ⟨ht,one_mem_two⟩).symm)

public theorem rigid : a = b := by
  obtain ⟨F,p,v⟩ := h.sequence
  exact p.rigid h.inside v

end Bridge

end
end MandelbrotArea.Rigidity
