module

public import MandelbrotArea.SeamLiftGuard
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
/-!
# A certified deformation of a regular gluing seam
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Seam
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor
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

/-- Data for deforming a gluing disk with no boundary assumptions
on the original family domains. Norm controls hold on the whole plane. -/
public structure Move (P : ℂ × ℂ → ℂ → ℂ) (p : ℂ × ℂ) (W T S : Set ℂ)
    (Δ : ℂ × ℂ → ℂ → ℂ) (t : ℂ × ℂ) : Prop where
  smooth : ContDiff ℝ 2 (Δ t)
  norm : ∀ z, ‖fderiv ℝ (Δ t) z‖ ≤ 1/4
  jet : ∀ z, Jet Δ t z
  support : ∀ z ∉ W ∩ P p ⁻¹' T, Δ t z = 0
  boundary : ∀ z ∈ frontier S, P t (z + Δ t z) = P p z
  image : ∀ A : ℂ ≃ₜ ℂ, (∀ z, A z = z + Δ t z) →
    A 0 = 0 ∧ closure (A '' S) ⊆ W ∩ P t ⁻¹' T ∧ filled (P t) W ⊆ A '' S ∧
      filled (P t) (A '' S) = filled (P t) W

/-- A smooth, parameter-holomorphic displacement for the gluing seam
that retains the full marked invariant set. -/
public theorem prepare (d : Region P D W T) (m : p ∈ D)
    (h : (0:ℂ) ∈ filled (P p) W)
    (o : IsOpen S) (a : filled (P p) W ⊆ S) (l : closure S ⊆ W ∩ P p ⁻¹' T)
    (j : ∀ x ∈ frontier S, P p x ∉ closure (W ∩ P p ⁻¹' T)) :
    ∃ Δ : ℂ × ℂ → ℂ → ℂ, (∀ z, Δ p z = 0) ∧ ∀ᶠ t in 𝓝 p, Move P p W T S Δ t := by
  have q := d.fiber _ m
  rw [← d.filled_eq] at a h
  obtain ⟨B,C,b⟩ := band q h o a l j
  obtain ⟨Y,u,s,y,v,r⟩ := b.support q
  have c := q.relatively_compact.of_isClosed_subset isClosed_frontier
    ((frontier_subset_closure.trans l).trans subset_closure)
  have w : Y ⊆ W :=
    (y.trans (subset_closure.trans b.guard)).trans inter_subset_left
  obtain ⟨Δ,e⟩ := adjust d m c u s w r
  refine ⟨Δ,e.base,?_⟩
  filter_upwards [b.nearby d m,e.uniform d.compact w (by norm_num : (0:ℝ) < 1/4),
    e.seam c] with t n g f
  have z (x) (i : x ∉ B) : Δ t x = 0 := (e.away x (mt (@y x) i)).self_of_nhds t
  refine ⟨g.1,fun x ↦ (g.2 x).2.2.le,fun x ↦ (g.2 x).1,
    fun x i ↦ z x (fun y ↦ i (b.guard (subset_closure y))),fun x i ↦
    (f x i).self_of_nhds,?_⟩
  intro A k
  exact b.moved n.1 n.2 A (fun x i ↦ by rw [k,z _ i,add_zero])
    (fun x i ↦ by rw [k,(e.away x (v _ i)).self_of_nhds t,add_zero])

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
