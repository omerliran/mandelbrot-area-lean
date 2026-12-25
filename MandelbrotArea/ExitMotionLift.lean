module

public import MandelbrotArea.ExitMotionTrack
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
# Lifting every finite first exit over a single parameter disk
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
/-- The first exit or its parent stays in the core at every
parameter. Both analytic sections are therefore admissible tracks. -/
public lemma Track.pair (d : Family F A B L J r R) (p : Track F L J r f)
    (j : ‖J 0 (f 0)‖ < 4) :
    ∃ g h : ℂ → ℂ, Track F L J r g ∧ Track F L J r h ∧
      ∀ t ∈ ball (0:ℂ) r, Duo (F t) (A t) (f t) (g t) (h t) := by
  have s (t) (i : t ∈ ball (0:ℂ) r) :=
    (d.cell t i).inside (p.radius d j i) (p.regular d i)
  obtain ⟨g,h,a,b,e⟩ := d.panel.pair (p.analytic d) (fun t i ↦ (s t i).1)
    (fun _ i ↦ p.regular d i)
  refine ⟨g,h,.back p a ?_,.back p b ?_,e⟩
  · intro t i
    obtain ⟨u,v⟩ := (e t i).left
    exact ⟨(s t i).2 _ u v,v⟩
  intro t i
  obtain ⟨u,v⟩ := (e t i).right
  exact ⟨(s t i).2 _ u v,v⟩

public lemma Track.lift (d : Family F A B L J r R) (p : Track F L J r f)
    (j : x ∈ L 0) (u : F 0 x = f 0) :
    ∃ g, Track F L J r g ∧ g 0 = x := by
  have s := d.cell 0 d.origin
  obtain ⟨g,h,a,b,e⟩ := p.pair d (by rw [← u]; exact s.core j)
  rcases (e _ d.origin).exhaust s.ql (s.frame.compact (subset_closure j)) u with m|m
  · exact ⟨g,a,m.symm⟩
  exact ⟨h,b,m.symm⟩

public lemma Family.exists_track (d : Family F A B L J r R)
    (u : x ∉ filled (F 0) (A 0)) : ∃ f, Track F L J r f ∧ f 0 = x := by
  have e : ∃ n, (F 0)^[n] x ∉ A 0 := not_forall.mp u
  obtain ⟨n,e⟩ := e
  clear u
  induction n generalizing x with
  | zero =>
    have j : x ∉ L 0 := fun v ↦ e ((d.cell _ d.origin).frame.compact (subset_closure v))
    exact ⟨_,.ray (J 0 x) (Normalize.outside (d.cell _ d.origin).frame j),
      (J 0).symm_apply_apply x⟩
  | succ n ih =>
    by_cases j : x ∈ L 0
    · obtain ⟨f,p,w⟩ := ih (x:=F 0 x) e
      exact p.lift d j w.symm
    exact ⟨_,.ray (J 0 x) (Normalize.outside (d.cell _ d.origin).frame j),
      (J 0).symm_apply_apply x⟩

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
