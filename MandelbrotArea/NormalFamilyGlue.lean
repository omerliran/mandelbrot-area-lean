module

public import MandelbrotArea.NormalFamilyOutside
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

import Ray.Multibrot.Basic
import Ray.Multibrot.Isomorphism
import Ray.Misc.Cobounded
/-!
# Limits through a moving gluing disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Temperate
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

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

open RiemannSphere OneDimension Renorm.Julia
open scoped OnePoint RiemannSphere

open Variation
variable {α C₀ : ℝ} {β₀ : ℝ → ℝ}

variable {ι₀ : Type} {A₁ : ι₀ → ℂ → ℂ ≃ₜ ℂ} {u₀ : Ultrafilter ι₀} {ω : ℝ → ℝ}
/-- The exterior equation has a fixed source label z. The translated
gluing disk is evaluated at J z, never at a point whose membership
could depend on the parameter. -/
public lemma move (f : ℂ → ℂ) (J Φ : ℂ ≃ₜ ℂ) (S : Set ℂ) (z : ℂ) :
    plane f (J '' S) (J.symm.trans Φ) (J z) =
      if z ∈ S then f (J z) else J (outer Φ z) := by
  by_cases i : z ∈ S
  · simp only [plane,piecewise,J.injective.mem_set_image,i,ite_true]
  simp only [plane,piecewise,J.injective.mem_set_image,i,ite_false,outer,
    Homeomorph.trans_apply,J.symm_apply_apply]
  rfl

variable {Y : ℂ × ℂ → ℂ ≃ₜ ℂ} {η : ι₀ → ℂ × ℂ} {l₀ : Filter ι₀}
variable {H₀ : ℂ × ℂ → ℂ ≃ₜ ℂ}

public lemma fixed_source (d : Region P D W T) (m : q ∈ D)
    (s : Y q '' S ⊆ W)
    (t : Tendsto η l₀ (𝓝 q))
    (j : ∀ z, ContinuousAt (fun p ↦ Y p z) q) (z) :
    Tendsto (fun i ↦ plane (P (η i)) (Y (η i) '' S) ((Y (η i)).symm.trans Φ)
      (Y (η i) z)) l₀ (𝓝 (plane (P q) (Y q '' S) ((Y q).symm.trans Φ) (Y q z))) := by
  simp only [move]
  by_cases i : z ∈ S
  · simp only [i,ite_true]
    have y := (d.joint q m _ (subset_closure (s (mem_image_of_mem _ i)))).continuousAt
    exact y.tendsto.comp (t.prodMk_nhds ((j z).tendsto.comp t))
  simp only [i,ite_false]
  exact (j _).tendsto.comp t

/-- Passage of the full equation to a limit. -/
public theorem pass [l₀.NeBot] (d : Region P D W T) (m : q ∈ D)
    (s : Y q '' S ⊆ W) (o : (0:ℂ) ∈ W)
    (t : Tendsto η l₀ (𝓝 q)) (j : ∀ z, ContinuousAt (fun p ↦ Y p z) q)
    (u : ∀ i, Control (H₀ (η i)) B ω)
    (n : ∀ z, Tendsto (fun i ↦ H₀ (η i) z) l₀ (𝓝 (H₁ z)))
    (e : ∀ i z, H₀ (η i) (plane (P (η i)) (Y (η i) '' S) ((Y (η i)).symm.trans Φ) z) =
      quad (H₀ (η i) (P (η i) 0)) (H₀ (η i) z)) :
    Tendsto (fun i ↦ H₀ (η i) (P (η i) 0)) l₀ (𝓝 (H₁ (P q 0))) ∧
      ∀ z, H₁ (plane (P q) (Y q '' S) ((Y q).symm.trans Φ) z) = quad (H₁ (P q 0)) (H₁ z) := by
  have g : Tendsto (fun i ↦ P (η i) 0) l₀ (𝓝 (P q 0)) :=
    (d.joint q m _ (subset_closure o)).continuousAt.tendsto.comp
      (t.prodMk_nhds tendsto_const_nhds)
  have v := evaluation (F:=fun i ↦ H₀ (η i)) u (n _) g
  refine ⟨v,fun w ↦ ?_⟩
  obtain ⟨z,rfl⟩ := (Y q).surjective w
  have b := evaluation (F:=fun i ↦ H₀ (η i)) u (n _) ((j z).tendsto.comp t)
  have r := evaluation (F:=fun i ↦ H₀ (η i)) u (n _)
    (fixed_source (Φ:=Φ) d m s t j z)
  exact tendsto_nhds_unique (r.congr fun i ↦ e i _) ((b.pow 2).add v)

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
