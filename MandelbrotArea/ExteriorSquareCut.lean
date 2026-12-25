module

public import MandelbrotArea.ExteriorSquareJoint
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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

/-!
# A common bidisk cutting out the label locus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace AccessPlane
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

variable {L : ℂ × ℂ → ℂ ≃ₜ ℂ} {Z E₀ : Set (ℂ × ℂ)}

/-- Holomorphic equations for the exterior change and the conjugacy
on the interior, with a common open domain for all the tests. -/
public theorem cut (d : Region P D W T) (m : q ∈ D) (s : closure S ⊆ W)
    (o : IsOpen E₀) (j : q ∈ E₀) (l : ∀ z, L q z = z)
    (h : ∀ z, AnalyticOnNhd ℂ (fun t ↦ L t z) E₀)
    (b : ∀ᶠ t in 𝓝 q, (∀ z, AnalyticAt ℂ (fun u ↦ J₀ u z) t) ∧
      (t ∈ Z ↔ (∀ z ∉ S, L t z = J₀ t z) ∧
        ∀ z ∈ S, L t (P q z) = P t (L t z))) :
    CutAt Z q.1 q.2 := by
  have k := d.compact.of_isClosed_subset isClosed_closure (s.trans subset_closure)
  have u : ∀ᶠ t in 𝓝 q, ∀ z ∈ closure S, L t z ∈ W := by
    apply DiskIndex.tube k
    intro z i
    exact (joint o j h l z).eventually (d.buffer.eventually_mem (by
      change L q z ∈ W;rw [l];exact s i))
  obtain ⟨r,p,v⟩ := Metric.mem_nhds_iff.mp ((d.domain.eventually_mem m).and
    ((o.eventually_mem j).and (b.and u)))
  have v := (show ball q.1 r ×ˢ ball q.2 r ⊆ ball q r by rw [ball_prod_same]).trans v
  refine ⟨r,p,?_⟩
  intro t i a
  by_cases w : ∀ z ∉ S, L t z = J₀ t z
  · have n : ¬∀ z ∈ S, L t (P q z) = P t (L t z) :=
      fun n ↦ a ((v i).2.2.1.2.mpr ⟨w,n⟩)
    push Not at n
    obtain ⟨z,f,g⟩ := n
    refine ⟨fun y ↦ L y (P q z) - P y (L y z),?_,?_,sub_ne_zero.mpr g⟩
    · intro y e
      obtain ⟨c,k,_,l⟩ := v e
      exact (h _ _ k).sub ((d.joint y c _ (subset_closure (l z (subset_closure f)))).comp_of_eq
        (analyticAt_id.prod (h z _ k)) rfl)
    intro y e
    exact sub_eq_zero.mpr (((v e.1).2.2.1.2.mp e.2).2 z f)
  push Not at w
  obtain ⟨z,f,g⟩ := w
  refine ⟨fun y ↦ L y z - J₀ y z,?_,?_,sub_ne_zero.mpr g⟩
  · intro y e
    exact (h z y (v e).2.1).sub ((v e).2.2.1.1 z)
  intro y e
  exact sub_eq_zero.mpr (((v e.1).2.2.1.2.mp e.2).1 z f)

end AccessPlane
end
end MandelbrotArea.Periods.Parapuzzle
