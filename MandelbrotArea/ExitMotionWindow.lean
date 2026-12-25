module

public import MandelbrotArea.ExitMotionEscape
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
# Restricting the motion to bounded disks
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
/-- A dense motion which is fixed near infinity. -/
public structure Supported (E : Set ℂ) (N : ℂ → ℂ → ℂ) (r R : ℝ) : Prop where
  dense : Dense E
  motion : HolomorphicMotion 0 r E N
  far : ∀ x, R ≤ ‖x‖ → x ∈ E ∧ ∀ t ∈ ball (0:ℂ) r, N t x = x

public lemma Supported.window (d : Supported E N r R) (l : 0 ≤ s) (u : R ≤ s) :
    BoundedHolomorphicMotion 0 r (ball (0:ℂ) s ∩ E) s N := by
  refine ⟨d.motion.mono_set inter_subset_right,l,?_⟩
  intro t i x j
  by_contra! w
  obtain ⟨m,k⟩ := d.far _ (u.trans w.le)
  have y : N t x = x := d.motion.inj _ i m j.2 (k t i)
  rw [y] at w
  exact w.not_ge (mem_ball_zero_iff.mp j.1).le

public lemma Supported.local_eq (d : Supported E N r R)
    (l : x ∈ ball (0:ℂ) s) : x ∈ closure (ball (0:ℂ) s ∩ E) ∧
      ∀ t, motionExt E N t x = motionExt (ball (0:ℂ) s ∩ E) N t x := by
  refine ⟨isOpen_ball.inter_closure ⟨l,d.dense x⟩,?_⟩
  intro t
  have i : ball (0:ℂ) s ∈ 𝓝[E] x := mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds l)
  rw [motionExt,motionExt,nhdsWithin_inter_of_mem i]

public lemma Supported.agree (d : Supported E N r R) (i : a ∈ ball (0:ℂ) r)
    (j : x ∈ E) : motionExt E N a x = N a x := by
  let s := max R (‖x‖ + 1)
  have l : ‖x‖ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have v := mem_ball_zero_iff.mpr l
  rw [(d.local_eq v).2 a]
  exact motionExt_eq_on (d.window ((norm_nonneg _).trans l.le) (le_max_left _ _)) i ⟨v,j⟩

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
