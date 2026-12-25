module

public import MandelbrotArea.AttractingLabelPath
public import MandelbrotArea.BoundarySliceLabels
public import MandelbrotArea.MultiplierAccess
public import MandelbrotArea.SurgeryHybridBasin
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
# Trapping disks in a holomorphic family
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
/-- A finite trapping test for membership in the filled interior of a
polynomial-like map. The domain need not be forward invariant. -/
public lemma trap (p : 0 < n) (e : f^[n] x = x)
    (d : HasDerivAt (f^[n]) μ x) (m : ‖μ‖ < 1)
    (a : ∀ᶠ z in 𝓝 x, ∀ i ∈ Iio n, f^[i] z ∈ U) : x ∈ interior (filled f U) := by
  have t : ∀ᶠ z in 𝓝 x, dist (f^[n] z) x ≤ dist z x := by
    have g := d.tendsto_slope.norm.eventually (gt_mem_nhds m)
    filter_upwards [eventually_nhdsWithin_iff.mp g] with z k
    by_cases b : z = x
    · simp [b,e]
    specialize k b
    rw [slope_def_field,norm_div,div_lt_one (norm_sub_pos_iff.mpr b),e] at k
    simpa only [dist_eq_norm] using k.le
  obtain ⟨r,l,b⟩ := Metric.eventually_nhds_iff.mp (t.and a)
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds x l) ?_)
  intro z j i
  have v (q : ℕ) : dist ((f^[n])^[q] z) x < r := by
    induction q with
    | zero => exact j
    | succ q ih => rw [iterate_succ_apply'];exact (b ih).1.trans_lt ih
  rw [show f^[i] = f^[i%n] ∘ (f^[n])^[i/n] by rw [← iterate_mul,← iterate_add,Nat.mod_add_div]]
  exact (b (v (i/n))).2 _ (Nat.mod_lt i p)

/-- Composition along a finite base orbit only requires holomorphy
at the points of that orbit. -/
public lemma steps (d : Region P D W T) (m : q ∈ D) (i : x ∈ filled (P q) W) (n : ℕ) :
    AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ ↦ (P z.1)^[n] z.2) (q,x) := by
  induction n with
  | zero => exact analyticAt_snd
  | succ n l =>
    simp only [iterate_succ_apply']
    exact (d.joint q m _ (subset_closure (i n))).comp_of_eq (analyticAt_fst.prod l) rfl

public lemma stages (d : Region P D W T) (m : q ∈ D) (i : x ∈ filled (P q) W) (n : ℕ) :
    ∀ᶠ z : (ℂ × ℂ) × ℂ in 𝓝 (q,x), ∀ k ∈ Iio n, (P z.1)^[k] z.2 ∈ W := by
  rw [eventually_all_finite (finite_Iio n)]
  exact fun k _ ↦ (steps d m i k).continuousAt.eventually (d.buffer.eventually_mem (i k))

end Sink
end
end MandelbrotArea.Periods.Parapuzzle
