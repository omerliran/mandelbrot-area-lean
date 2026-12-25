module

public import MandelbrotArea.ExitMotionPreimages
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
# Analytic continuation through the moving preimage disks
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
/-- Start from the exterior and lift a finite number of times, always
in the moving gluing disk. The time of first exit is implicit. -/
public inductive Track (F : ℂ → ℂ → ℂ) (L : ℂ → Set ℂ)
    (J : ℂ → ℂ ≃ₜ ℂ) (r : ℝ) : (ℂ → ℂ) → Prop
  | ray (z : ℂ) (h : 2 ≤ ‖z‖) : Track F L J r (fun t ↦ (J t).symm z)
  | back {f g : ℂ → ℂ} (p : Track F L J r f)
      (a : AnalyticOnNhd ℂ g (ball 0 r))
      (e : ∀ t ∈ ball (0:ℂ) r, g t ∈ L t ∧ F t (g t) = f t) :
      Track F L J r g

public lemma Track.analytic (d : Family F A B L J r R) (p : Track F L J r f) :
    AnalyticOnNhd ℂ f (ball 0 r) := by
  cases p with
  | ray z _ => exact d.exterior z
  | back _ a _ => exact a

public lemma Track.escapes (d : Family F A B L J r R) (p : Track F L J r f)
    (i : a ∈ ball (0:ℂ) r) : f a ∉ filled (F a) (A a) := by
  induction p with
  | ray z h => exact fun l ↦ unround (d.cell a i).frame h ((d.cell a i).frame.contains l)
  | back _ _ e ih =>
    intro v
    apply ih
    rw [← (e a i).2]
    exact Envelope.repeat_filled v 1

public lemma Track.regular (d : Family F A B L J r R) (p : Track F L J r f)
    (i : a ∈ ball (0:ℂ) r) : f a ≠ F a 0 := by
  intro h
  apply p.escapes d i
  rw [h]
  exact Envelope.repeat_filled (d.cell a i).connected 1

public lemma Track.radius (d : Family F A B L J r R) (p : Track F L J r f)
    (j : ‖J 0 (f 0)‖ < 4) (i : a ∈ ball (0:ℂ) r) : ‖J a (f a)‖ < 4 := by
  cases p with
  | ray z h => simpa only [Homeomorph.apply_symm_apply] using j
  | back _ _ e => exact (small (d.cell a i).frame (e a i).1).trans (by norm_num)

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
