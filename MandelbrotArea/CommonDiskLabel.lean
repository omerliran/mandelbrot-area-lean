module

public import MandelbrotArea.CommonDiskTrack
public import MandelbrotArea.CenterDiskAccumulation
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
# Center accumulation supplies the missing boundary alternative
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
variable {L : ℂ → Set ℂ}

/-- The remaining regularity requirements on a local choice of
straightening, apart from existence of principal charts. The analytic
condition concerns only vertical disks wholly in the connected locus. -/
public structure Labels (P : ℂ × ℂ → ℂ → ℂ) (W T : Set ℂ) (J : ℂ → ℂ → ℂ)
    (D : Set (ℂ × ℂ)) : Prop where
  chart : ∀ p ∈ D, ∃ A : ℂ ≃ₜ ℂ, Principal (P p) (W ∩ P p ⁻¹' T) (J p.1 p.2) A
  continuous : ContinuousOn (uncurry J) D
  equations : ∀ p ∈ D, J p.1 p.2 ∈ M → CutAt (Fiber J (J p.1 p.2)) p.1 p.2
  stable : ∀ p ∈ D, p.2 ∈ interior (J p.1 ⁻¹' M) → AnalyticAt ℂ (J p.1) p.2

/-- A local regularity question in a fixed parameter bidisk. It
involves no injectivity, degree, overlap, or transfer assumption. -/
@[expose] public def Regularity : Prop :=
  ∀ {P D W T}, Region P D W T → ∀ a, (a,0) ∈ D → (0:ℂ) ∈ filled (P (a,0)) W →
    ∃ (r : ℝ) (J : ℂ → ℂ → ℂ), 0 < r ∧ ball (a,0) r ⊆ D ∧ Labels P W T J (ball (a,0) r)

public lemma Labels.marks (s : Region P D W T) (l : Labels P W T J (ball (a,0) r))
    (b₀ : b ∈ ball a r) :
    Marks (fun x ↦ P (b,x)) 0 W (J b) := by
  apply marks_cut (L:=fun _ ↦ T)
  filter_upwards [ball_mem_nhds (0:ℂ) ((dist_nonneg.trans_lt (mem_ball.mp b₀)))] with x i
  exact ⟨subset_closure.trans s.inside,l.chart (b,x) (by rw [← ball_prod_same];exact ⟨b₀,i⟩)⟩

public lemma Labels.surface (s : Region P D W T) (l : Labels P W T J (ball (a,0) r))
    (p : 0 < r) (k : ball (a,0) r ⊆ D) :
    Surface J (ball a r) (ball 0 r) M := by
  have e {b x : ℂ} (m : b ∈ ball a r) (i : x ∈ ball (0:ℂ) r) :
      (b,x) ∈ ball (a,0) r := by rw [← ball_prod_same];exact ⟨m,i⟩
  refine ⟨isOpen_ball,isOpen_ball,(convex_ball _ _).isPreconnected,
    by rw [ball_prod_same];exact l.continuous,fun b m x i ↦ l.equations _ (e m i),?_,?_⟩
  · intro b m x i h
    apply l.stable (b,x) (e m i)
    have c : ContinuousAt (J b) x :=
      (l.continuous.continuousAt (isOpen_ball.mem_nhds (e m i))).comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl
    exact mem_interior_iff_mem_nhds.mpr (c.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h))
  intro b m x i h
  by_cases u : x ∈ interior (J b ⁻¹' M)
  · exact Or.inl (l.stable _ (e m i) u)
  exact Or.inr ((s.panel p (fun _ v ↦ k (e m v))).boundary
    (fun _ v ↦ l.chart _ (e m v)) i h u)

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle
