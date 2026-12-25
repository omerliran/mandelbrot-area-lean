module

public import MandelbrotArea.PerturbSquareReturn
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
/-!
# Locally constant targets in analytic families of marked returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- Stability at one marked fiber over an arbitrary topological parameter
space. After shrinking, both the ambient buffer and the target are fixed
on a neighborhood. The entire original filled set lies in the buffer. -/
public theorem persistence (q : QuadraticLike (F s) U V) (h : (0:ℂ) ∈ filled (F s) U)
    (d : ∀ x ∈ U, ∀ᶠ y : ι × ℂ in 𝓝 (s,x),
      ContinuousAt (uncurry F) y ∧ AnalyticAt ℂ (F y.1) y.2)
    (e : ∀ᶠ t in 𝓝 s, deriv (F t) 0 = 0) :
    ∃ W, IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧ filled (F s) U ⊆ W ∧
      ∀ᶠ t in 𝓝 s, closure (W ∩ F t ⁻¹' U) ⊆ W ∧
        QuadraticLike (F t) (W ∩ F t ⁻¹' U) U ∧
        ∀ x ∈ closure W, ContinuousAt (uncurry F) (t,x) ∧ AnalyticAt ℂ (F t) x := by
  obtain ⟨φ,ψ,u,v,z,j⟩ := q.degree_two
  obtain ⟨K,k,w,i⟩ := absorb v q.relatively_compact q.inside
  let r := (3+K)/4
  have p : 0 < r := by positivity
  have a : K < r^2 := by unfold r;nlinarith
  have y : r < 1 := by unfold r;linarith
  obtain ⟨R,l,g⟩ := exists_between y
  obtain ⟨B,b,c⟩ := exists_between g
  obtain ⟨δ,m,n⟩ := return_map u v z q.open_source q.relatively_compact p l b c i a
  obtain ⟨o,t,x⟩ := buffer u g
  have A : U ⊆ ψ '' ball 0 (R^2) :=
    (subset_closure.trans i).trans (image_mono (ball_subset_ball
      (a.trans ((sq_lt_sq₀ p.le (p.trans l).le).mpr l)).le))
  have C : ContinuousAt (fun t ↦ F t 0) s :=
    (d 0 (h 0)).self_of_nhds.1.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  refine ⟨_,o,t,x,retained u v j (p.trans l) g A,?_⟩
  filter_upwards [uniform u v q.open_target j d c m,e,
    C.eventually (q.open_source.eventually_mem (show F s 0 ∈ U from h 1))] with t H a L
  have D := n _ L a (fun x k ↦ (H x k).2)
  refine ⟨D.1,D.2,?_⟩
  intro x i
  have E := closure_image (u.analytic.continuousOn.mono (closedBall_subset_ball g))
  obtain ⟨z,k,rfl⟩ := E i
  have f₀ := H z (closedBall_subset_closedBall b.le k)
  exact ⟨f₀.1,f₀.2.1⟩

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
