module

public import MandelbrotArea.PerturbSquareFamily
public import MandelbrotArea.CollarGermReturn
public import MandelbrotArea.CollarGermQuadratic
public import MandelbrotArea.CenterDiskBranch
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
# Analytic disks inside one fixed isolating neighborhood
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

/-- A local two-parameter analytic family in fixed dynamical disks.
The actual source is cut out by the target, with a strict margin. -/
public structure Region (P : ℂ × ℂ → ℂ → ℂ) (D : Set (ℂ × ℂ)) (W T : Set ℂ) : Prop where
  domain : IsOpen D
  buffer : IsOpen W
  compact : IsCompact (closure W)
  inside : closure W ⊆ T
  joint : ∀ p ∈ D, ∀ x ∈ closure W, AnalyticAt ℂ (uncurry P) (p,x)
  margin : ∀ p ∈ D, closure (W ∩ P p ⁻¹' T) ⊆ W
  fiber : ∀ p ∈ D, QuadraticLike (P p) (W ∩ P p ⁻¹' T) T

public lemma Region.limit (d : Region P D W T) (m : p ∈ D) :
    Buffer P p W :=
  buffer_cut d.compact (d.fiber p m).open_target d.inside
    (fun _ i ↦ (d.joint _ m _ i).continuousAt) (d.margin p m)

public lemma Region.filled_eq (d : Region P D W T) (p : ℂ × ℂ) :
    filled (P p) (W ∩ P p ⁻¹' T) = filled (P p) W :=
  cut (subset_closure.trans d.inside)

public lemma Region.slice (d : Region P D W T) (m : (a,x) ∈ D) :
    Buffer (fun t ↦ P (a,t)) x W := by
  have u := d.limit m
  refine ⟨u.compact,?_,u.inside⟩
  intro z i
  exact (u.joint z i).comp_of_eq
    ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd) rfl

/-- A transverse parameter disk gives the analytic family needed for
center accumulation. -/
public lemma Region.panel (d : Region P D W T) (l : 0 < r)
    (m : ∀ t ∈ ball x r, (a,t) ∈ D) :
    Trail.Panel (fun t ↦ P (a,t)) (fun t ↦ W ∩ P (a,t) ⁻¹' T) (fun _ ↦ T) x r := by
  have b (t) (i : t ∈ ball x r) (z) (v : z ∈ W) :
      AnalyticAt ℂ (fun y : ℂ × ℂ ↦ P (a,y.1) y.2) (t,z) :=
    (d.joint _ (m _ i) _ (subset_closure v)).comp_of_eq
      ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl
  refine ⟨l,fun t i ↦ d.fiber _ (m t i),?_,fun t i z v ↦ b _ i _ v.1,?_⟩
  · intro t i z v
    exact (continuousAt_snd.eventually (d.buffer.eventually_mem v.1)).and
      ((b _ i _ v.1).continuousAt.eventually
        ((d.fiber _ (m _ i)).open_target.eventually_mem v.2))
  obtain ⟨B,h⟩ := d.compact.isBounded.exists_norm_le
  exact ⟨max B 0,le_max_right _ _,fun _ _ _ i ↦
    (h _ (subset_closure i.1)).trans (le_max_left _ _)⟩

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle
