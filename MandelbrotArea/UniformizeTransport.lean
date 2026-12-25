module

public import MandelbrotArea.UniformizeCoordinates
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible

/-!
# Quadratic-like maps on the actual transported domains
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

variable {H : ℂ ≃ₜ ℂ}

/-- A local conjugacy carries precisely the filled sets in the two
specified source domains. -/
public lemma carries (t : ∀ z ∈ U, g (H z) = H (f z)) :
    H '' filled f U = filled g (H '' U) := by
  ext x
  constructor
  · rintro ⟨z,i,rfl⟩ n
    have k : g^[n] (H z) = H (f^[n] z) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',ih,t _ (i n),iterate_succ_apply' f n]
    rw [k]
    exact mem_image_of_mem _ (i n)
  intro i
  have b (n : ℕ) : g^[n] x = H (f^[n] (H.symm x)) := by
    induction n with
    | zero => exact (H.apply_symm_apply x).symm
    | succ n ih =>
      have e := i n
      rw [ih,H.injective.mem_set_image] at e
      rw [iterate_succ_apply',ih,t _ e,iterate_succ_apply' f n]
  refine ⟨H.symm x,fun n ↦ ?_,H.apply_symm_apply x⟩
  have j := i n
  rwa [b n,H.injective.mem_set_image] at j

/-- The homeomorphism itself need not be holomorphic or smooth. Only
the transported map on its actual open source must be holomorphic. -/
public theorem transport (q : QuadraticLike f U V) (e : H 0 = 0)
    (d : AnalyticOnNhd ℂ g (H '' U)) (t : ∀ z ∈ U, g (H z) = H (f z)) :
    QuadraticLike g (H '' U) (H '' V) := by
  refine ⟨H.isOpenMap _ q.open_source,H.isOpenMap _ q.open_target,
    H.image_closure U ▸ q.relatively_compact.image H.continuous,
    ?_,d,?_,?_,coordinates q e d t⟩
  · rw [← H.image_closure]
    exact image_mono q.inside
  · rintro _ ⟨z,i,rfl⟩
    rw [t z i]
    exact mem_image_of_mem _ (q.maps i)
  intro K m k
  have b : H.symm '' K ⊆ V := by
    rintro _ ⟨y,j,rfl⟩
    obtain ⟨x,i,rfl⟩ := m j
    simpa using i
  have a : H '' U ∩ g ⁻¹' K = H '' (U ∩ f ⁻¹' (H.symm '' K)) := by
    ext x
    constructor
    · rintro ⟨⟨z,i,rfl⟩,y⟩
      rw [mem_preimage,t z i] at y
      exact ⟨z,⟨i,_,y,H.symm_apply_apply _⟩,rfl⟩
    rintro ⟨z,⟨i,r⟩,rfl⟩
    refine ⟨mem_image_of_mem _ i,?_⟩
    obtain ⟨w,h,j⟩ := r
    rw [mem_preimage,t z i,← j,H.apply_symm_apply]
    exact h
  rw [a]
  exact (q.proper _ b (k.image H.symm.continuous)).image H.continuous

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
