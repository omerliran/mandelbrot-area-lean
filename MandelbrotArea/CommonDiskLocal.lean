module

public import MandelbrotArea.CommonDiskFamily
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
# An open neighborhood of a connected return in two variables
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Corridor
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}

/-- A single central return gives an actual two-dimensional neighborhood
with fixed compact margins. -/
public theorem local_region (q : QuadraticLike (P p) U V) (h : (0:ℂ) ∈ filled (P p) U)
    (d : ∀ x ∈ U, AnalyticAt ℂ (uncurry P) (p,x))
    (e : ∀ᶠ t in 𝓝 p, deriv (P t) 0 = 0) :
    ∃ D W, p ∈ D ∧ Region P D W U ∧ filled (P p) U ⊆ W := by
  have k (x) (m : x ∈ U) : ∀ᶠ y : (ℂ × ℂ) × ℂ in 𝓝 (p,x),
      ContinuousAt (uncurry P) y ∧ AnalyticAt ℂ (P y.1) y.2 := by
    filter_upwards [(d _ m).eventually_analyticAt] with y s
    exact ⟨s.continuousAt,s.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl⟩
  obtain ⟨W,o,c,i,j,l⟩ := Folding.persistence q h k e
  have a : ∀ᶠ t in 𝓝 p, ∀ x ∈ closure W, AnalyticAt ℂ (uncurry P) (t,x) :=
    DiskIndex.tube c fun x n ↦ (d _ (i n)).eventually_analyticAt
  obtain ⟨D,m,u,g⟩ := _root_.mem_nhds_iff.mp (l.and a)
  exact ⟨D,W,g,⟨u,o,c,i,fun _ v ↦ (m v).2,fun _ v ↦ (m v).1.1,
    fun _ v ↦ (m v).1.2.1⟩,j⟩

/-- Shrinking the domain about its full invariant set leaves that set unchanged. -/
public lemma sandwich (l : S ⊆ T) (m : filled f T ⊆ S) :
    filled f S = filled f T := by
  exact Subset.antisymm (fun _ k n ↦ l (k n)) (fun _ k n ↦ m (Renorm.Envelope.repeat_filled k n))

/-- A principal chart is equally valid on a larger source carrying
exactly the same filled set. -/
public lemma enlarge {A : ℂ ≃ₜ ℂ} (d : Principal f U w A) (h : U ⊆ V)
    (e : filled f U = filled f V) : Principal f V w A := by
  obtain ⟨S,o,i,j,k⟩ := d.near
  exact ⟨d.zero,e ▸ d.principal,e ▸ d.conformal,
    ⟨S,o,e ▸ i,j.trans h,k⟩,e ▸ d.image⟩

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle
