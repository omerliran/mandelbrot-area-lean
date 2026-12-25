module

public import MandelbrotArea.AttractingLabelTrap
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
# Carrying a periodic multiplier through a straightening
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Sink
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam
variable {P : ℂ × ℂ → ℂ → ℂ} {D : Set (ℂ × ℂ)} {p q : ℂ × ℂ} {H : ℂ ≃ₜ ℂ}
  {W : Set ℂ} {k : ℕ} {μ : ℂ} {u₀ : ↑centers}
public lemma along (b : Principal f U w H) (i : x ∈ filled f U) (n : ℕ) :
    H (f^[n] x) = (quad w)^[n] (H x) := by
  obtain ⟨_,_,u,_,v⟩ := b.near
  induction n with
  | zero => rfl
  | succ n h => rw [iterate_succ_apply',iterate_succ_apply',
      v _ (u (Envelope.repeat_filled i n)),h]

/-- The multiplier can be read in either chart. No derivative of the
chart in the parameter direction occurs here. -/
public lemma read (b : Principal f U w H) (i : x ∈ interior (filled f U))
    (e : f^[n] x = x) (l : DifferentiableAt ℂ (f^[n]) x) :
    (quad w)^[n] (H x) = H x ∧ deriv (f^[n]) x = (orbit w (H x) n).2 := by
  have d := b.conformal.analyticOnNhd isOpen_interior x i
  have j := H.injective.injOn.deriv_ne_zero isOpen_interior i d
  have k : ((H : ℂ → ℂ) ∘ f^[n]) =ᶠ[𝓝 x] (quad w)^[n] ∘ H :=
    (isOpen_interior.eventually_mem i).mono fun _ m ↦ along b (interior_subset m) _
  have t := along b (interior_subset i) n
  rw [e] at t
  have o : HasDerivAt H (deriv H x) (f^[n] x) := by rw [e];exact d.differentiableAt.hasDerivAt
  have y := (o.comp x l.hasDerivAt).congr_of_eventuallyEq k.symm
  have z := (state w (H x) n).2.comp x d.differentiableAt.hasDerivAt
  exact ⟨t.symm,mul_left_cancel₀ j ((y.unique z).trans (mul_comm _ _))⟩

public lemma marked (h : Principal f U w H) (l : Attracts w z n) :
    ∃ x ∈ interior (filled f U), H x = z ∧ f^[n] x = x := by
  have s := Surgery.Hybrid.basin l
  rw [← (h.chart l.mem).image,← H.image_interior] at s
  obtain ⟨x,i,rfl⟩ := s
  exact ⟨x,i,rfl,H.injective ((along h (interior_subset i) n).trans l.fix)⟩

public lemma chart (u : ↑centers) (m : w ∈ (componentOf u).val) :
    ∃ z, Attracts w z (index u + 1) := by
  have l := (inverseBranch u).onto (center_mem u) (by
    rw [index,Nat.sub_add_cancel (period_pos _)])
  rw [← l] at m
  obtain ⟨t,i,rfl⟩ := m
  exact ⟨_,((inverseBranch u).multiplier i).1⟩

public lemma recover (u : ↑centers) (m : w ∈ (componentOf u).val)
    (d : Attracts w z (index u + 1)) :
    (inverseBranch u).g (orbit w z (index u + 1)).2 = w := by
  have l := (inverseBranch u).onto (center_mem u) (by
    rw [index,Nat.sub_add_cancel (period_pos _)])
  rw [← l] at m
  obtain ⟨t,i,rfl⟩ := m
  obtain ⟨a,e⟩ := (inverseBranch u).multiplier i
  rw [same_multiplier d a,e]

end Sink
end
end MandelbrotArea.Periods.Parapuzzle
