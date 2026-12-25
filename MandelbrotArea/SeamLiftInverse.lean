module

public import MandelbrotArea.CommonDiskEnd
public import MandelbrotArea.LocalZero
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
# A holomorphic inverse with a moving target and a uniqueness neighborhood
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

/-- Local holomorphic lifting with uniqueness among all nearby solutions.
The base parameter and the old dynamical coordinate may both move. -/
public theorem local_lift (h : AnalyticAt ℂ (uncurry A) (u,x))
    (b : deriv (A u) x ≠ 0) :
    ∃ (J : Z × ℂ → ℂ) (D : Set (Z × ℂ)), IsOpen D ∧ (u,x) ∈ D ∧
      AnalyticAt ℂ J (u,x) ∧ J (u,x) = x ∧
      (∀ᶠ y in 𝓝 (u,x), A y.1 (J y) = A u y.2) ∧
      ∀ t z w, (t,z) ∈ D → (t,w) ∈ D → A t z = A t w → z = w := by
  let V := fun y : Z × ℂ ↦ (y.1,A y.1 y.2)
  have v : AnalyticAt ℂ V (u,x) := analyticAt_fst.prod h
  let M := fderiv ℂ V (u,x)
  have k (a : Z × ℂ) (j : M a = 0) : a = 0 := by
    obtain ⟨y,z⟩ := a
    have e : M (y,z) = (y,fderiv ℂ (uncurry A) (u,x) (y,z)) := by
      rw [show M = _ from ((hasFDerivAt_fst (𝕜:=ℂ)).prodMk
        h.differentiableAt.hasFDerivAt).fderiv]
      rfl
    rw [e,Prod.ext_iff] at j
    obtain ⟨rfl : y = 0,q⟩ := j
    have d : deriv (A u) x = fderiv ℂ (uncurry A) (u,x) (0,1) :=
      (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x
        ((hasDerivAt_const x u).prodMk (hasDerivAt_id' x)) rfl).deriv
    have r : fderiv ℂ (uncurry A) (u,x) (0,z) = z * deriv (A u) x := by
      rw [d,show ((0:Z),z) = z • ((0:Z),(1:ℂ)) by simp,map_smul,smul_eq_mul]
    rw [r] at q
    exact Prod.ext rfl ((mul_eq_zero.mp q).resolve_right b)
  have m : Injective M := fun x y e ↦ sub_eq_zero.mp (k (x-y) (by rw [map_sub,e,sub_self]))
  have j : Bijective M := ⟨m,(LinearMap.injective_iff_surjective (f:=M.toLinearMap)).mp m⟩
  let i := (LinearEquiv.ofBijective M.toLinearMap j).toContinuousLinearEquiv
  have dr : HasStrictFDerivAt V i.toContinuousLinearMap (u,x) := v.hasStrictFDerivAt
  let : CompleteSpace Z := FiniteDimensional.complete ℂ Z
  let D := dr.toOpenPartialHomeomorph V
  have mem : (u,x) ∈ D.source := dr.mem_toOpenPartialHomeomorph_source
  let B := fun y : Z × ℂ ↦ (y.1,A u y.2)
  have l : AnalyticAt ℂ B (u,x) := analyticAt_fst.prod
    (h.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl)
  have inv := (D.analyticAt_symm' (i:=i) mem v rfl).comp_of_eq l rfl
  refine ⟨fun y ↦ (D.symm (B y)).2,D.source,D.open_source,mem,analyticAt_snd.comp inv,?_,?_,?_⟩
  · exact congrArg Prod.snd (D.left_inv mem)
  · have t : D.target ∈ 𝓝 (B (u,x)) := D.open_target.mem_nhds (D.map_source mem)
    filter_upwards [l.continuousAt.preimage_mem_nhds t] with y hy
    have a := congrArg Prod.fst (D.right_inv hy)
    change (D.symm (B y)).1 = y.1 at a
    have c : A (D.symm (B y)).1 (D.symm (B y)).2 = A u y.2 :=
      congrArg Prod.snd (D.right_inv hy)
    rw [a] at c
    exact c
  intro t z w l r e
  exact congrArg Prod.snd (D.injOn l r (Prod.ext rfl e))

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
