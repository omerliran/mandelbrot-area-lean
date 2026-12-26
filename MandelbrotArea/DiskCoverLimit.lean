module

public import MandelbrotArea.DiskCoverBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

/-!
# Selecting sections at moving base points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- A single ultrafilter can be used for the projection and all
section tests, even when the tests have different thresholds. -/
public theorem normal_disk (L : Ultrafilter ι) (o : IsOpen U)
    (p : ∀ᶠ i in (L : Filter ι), AnalyticOnNhd ℂ (F i) U ∧ MapsTo (F i) U disk) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧
      TendstoLocallyUniformlyOn F f (L : Filter ι) U ∧
      TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) (L : Filter ι) U := by
  apply Stationary.montel L o
  intro K _ k
  refine ⟨1,?_⟩
  filter_upwards [p] with i h
  exact ⟨h.1.mono k,fun _ t => (mem_ball_zero_iff.mp (h.2 (k t))).le⟩

public theorem eval_disk {X : ι → ℂ}
    (t : TendstoLocallyUniformlyOn F f (L : Filter ι) U)
    (o : IsOpen U) (p : x ∈ U) (a : AnalyticAt ℂ f x)
    (v : Tendsto X (L : Filter ι) (𝓝 x)) :
    Tendsto (fun i => F i (X i)) (L : Filter ι) (𝓝 (f x)) := by
  have e := o.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp t x p
  exact (a.continuousAt.tendsto.comp v).congr_uniformity (e.comp (tendsto_id.prodMk v))

/-- Retain the equation at a moving point as well as the right
inverse equations at every fixed point of the test domain. -/
public theorem branch_limit
    (c : ∀ i, Trial U (F i)) (t : TendstoLocallyUniformlyOn F P (L : Filter ι) disk)
    (o : IsOpen V) (s : IsSimplyConnected V) (b : V ⊆ U) (p : x ∈ disk) (y : P x ∈ V) :
    ∃ H : ι → ℂ → ℂ, ∀ᶠ i in (L : Filter ι), Branch (F i) V (H i) ∧ H i (F i x) = x := by
  have all (i : ι) : ∃ g : ℂ → ℂ, F i x ∈ V → Branch (F i) V g ∧ g (F i x) = x := by
    by_cases a : F i x ∈ V
    · obtain ⟨g,k⟩ := (c i).sections o s b p a
      exact ⟨g,fun _ => k⟩
    exact ⟨id,fun h => (a h).elim⟩
  choose H e using all
  exact ⟨H,((t.tendsto_at p).eventually (o.eventually_mem y)).mono e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
