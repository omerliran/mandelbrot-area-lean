module

public import MandelbrotArea.SeamLiftInverse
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
/-!
# Consistent holomorphic lifting by nearest preimage selection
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

/-- A definite selection even where no global branch exists. Only the
fibers meeting the compact search disk matter. -/
public lemma nearest {Y : Type} (A : Y → ℂ → ℂ) (u : Y) (k : IsCompact S) :
    ∃ J : Y × ℂ → ℂ, ∀ p : Y × ℂ, ContinuousOn (A p.1) S →
      ∀ w ∈ S, A p.1 w = A u p.2 →
        A p.1 (J p) = A u p.2 ∧ dist (J p) p.2 ≤ dist w p.2 := by
  have h (p : Y × ℂ) : ∃ x : ℂ, ContinuousOn (A p.1) S →
      ∀ w ∈ S, A p.1 w = A u p.2 →
        A p.1 x = A u p.2 ∧ dist x p.2 ≤ dist w p.2 := by
    let T := S ∩ A p.1 ⁻¹' {A u p.2}
    by_cases m : ContinuousOn (A p.1) S ∧ T.Nonempty
    · have c : IsCompact T := k.of_isClosed_subset
        (m.1.preimage_isClosed_of_isClosed k.isClosed isClosed_singleton) inter_subset_left
      obtain ⟨x,i,h⟩ := c.exists_isMinOn m.2 (f:=fun z ↦ dist z p.2)
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨x,fun _ w a b ↦ ⟨i.2,h (show w ∈ T from ⟨a,b⟩)⟩⟩
    exact ⟨0,fun c w a b ↦ (m ⟨c,w,a,b⟩).elim⟩
  choose J d using h
  exact ⟨J,d⟩

/-- A nearest preimage agrees locally with the unique holomorphic lift.
This patches the choices even when the circle winds around a branch value. -/
public theorem lift (k : IsCompact S) (c : ∀ᶠ t in 𝓝 u, ContinuousOn (A t) S) :
    ∃ J : Z × ℂ → ℂ, ∀ x ∈ interior S, AnalyticAt ℂ (uncurry A) (u,x) →
      deriv (A u) x ≠ 0 → J (u,x) = x ∧ AnalyticAt ℂ J (u,x) ∧
      ∀ᶠ y in 𝓝 (u,x), A y.1 (J y) = A u y.2 := by
  obtain ⟨J,d⟩ := nearest A u k
  refine ⟨J,?_⟩
  intro x i h b
  obtain ⟨H,D,o,m,a,z,l,r⟩ := local_lift h b
  obtain ⟨U,e,V,f,t⟩ := mem_nhds_prod_iff.mp (o.mem_nhds m)
  obtain ⟨ε,p,w⟩ := Metric.mem_nhds_iff.mp f
  have y : ∀ᶠ v in 𝓝 (u,x), dist (H v) v.2 + dist v.2 x < ε :=
    ((a.continuousAt.dist continuousAt_snd).add
      (continuousAt_snd.dist continuousAt_const)).eventually_lt continuousAt_const
      (by simpa [z] using p)
  have s : ∀ᶠ v in 𝓝 (u,x), H v ∈ S :=
    a.continuousAt.eventually (by rw [z];exact mem_interior_iff_mem_nhds.mp i)
  have n : J =ᶠ[𝓝 (u,x)] H := by
    filter_upwards [s,l,y,continuousAt_fst.eventually c,
      continuousAt_fst.preimage_mem_nhds e] with v g j q C m
    obtain ⟨h₀,h₁⟩ := d v C _ g j
    refine r v.1 (J v) (H v) (t ?_) (t ?_) (h₀.trans j.symm)
    · exact ⟨m,w (mem_ball.mpr ((dist_triangle _ v.2 _).trans_lt (by linarith)))⟩
    exact ⟨m,w (mem_ball.mpr ((dist_triangle _ v.2 _).trans_lt q))⟩
  exact ⟨n.self_of_nhds.trans z,a.congr n.symm,
    (n.and l).mono fun y v ↦ by rw [v.1];exact v.2⟩

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
