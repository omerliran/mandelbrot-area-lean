module

public import MandelbrotArea.ExitMotionWindow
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
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# The closure of the motion on a dense escaping set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace LiftDisk
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam Normalize Trail AccessPlane
variable {Φ Ψ H : ℂ ≃ₜ ℂ} {F : ℂ → ℂ → ℂ} {A B L : ℂ → Set ℂ}
  {J : ℂ → ℂ ≃ₜ ℂ} {h₀ : ℂ → ℂ} {m : ℕ}
variable {N : ℂ → ℂ → ℂ}
/-- Apply the bounded lambda lemma on windows containing both
points. The canonical extensions agree on overlapping open windows. -/
public lemma Supported.extension (d : Supported E N r R) :
    HolomorphicMotion 0 r univ (motionExt E N) := by
  have q (x y : ℂ) : ∃ s, x ∈ ball (0:ℂ) s ∧ y ∈ ball (0:ℂ) s ∧
      BoundedHolomorphicMotion 0 r (ball (0:ℂ) s ∩ E) s N := by
    obtain ⟨s,j⟩ := exists_gt (max R (max ‖x‖ ‖y‖))
    obtain ⟨u,v⟩ := max_lt_iff.mp j
    obtain ⟨l,k⟩ := max_lt_iff.mp v
    exact ⟨s,mem_ball_zero_iff.mpr l,mem_ball_zero_iff.mpr k,
      d.window ((norm_nonneg _).trans l.le) u.le⟩
  refine ⟨d.motion.R_pos,?_,?_,?_⟩
  · intro x _
    obtain ⟨s,l,_,m⟩ := q x x
    rw [(d.local_eq l).2 0]
    exact motionExt_base m (d.local_eq l).1
  · intro x _
    obtain ⟨s,l,_,m⟩ := q x x
    simp only [(d.local_eq l).2]
    exact motionExt_analytic m (d.local_eq l).1
  intro a i x _ y _ e
  obtain ⟨s,l,k,m⟩ := q x y
  rw [(d.local_eq l).2,(d.local_eq k).2] at e
  exact motionExt_injOn m i (d.local_eq l).1 (d.local_eq k).1 e

public lemma Supported.continuous (d : Supported E N r R) (i : a ∈ ball (0:ℂ) r) :
    Continuous (motionExt E N a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨s,j⟩ := exists_gt (max R ‖x‖)
  obtain ⟨u,v⟩ := max_lt_iff.mp j
  have l := mem_ball_zero_iff.mpr v
  have m := d.window ((norm_nonneg _).trans v.le) u.le
  have k : ∀ᶠ y in 𝓝 x, y ∈ closure (ball (0:ℂ) s ∩ E) :=
    (isOpen_ball.eventually_mem l).mono fun _ n ↦ (d.local_eq n).1
  have h := ((motionExt_continuousOn_prod m).comp
    (f:=fun y : ℂ ↦ (a,y)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ (n : _ ∈ closure (ball (0:ℂ) s ∩ E)) ↦ ⟨i,n⟩)).continuousAt k
  exact h.congr ((isOpen_ball.eventually_mem l).mono fun _ n ↦ ((d.local_eq n).2 a).symm)

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
