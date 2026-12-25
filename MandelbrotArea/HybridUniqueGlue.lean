module

public import MandelbrotArea.HybridUniqueBound
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# A global conjugacy with prescribed exterior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
namespace Bridge
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
public lemma agree (b : ℂ) (H : ℂ ≃ₜ ℂ) (i : z ∈ body a) : replace a b H z = H z := by
  rw [replace,ite_eq_left i]

public lemma away (b : ℂ) (H : ℂ ≃ₜ ℂ) (i : z ∉ body a) :
    replace a b H z = external b (Julia.coord a z) := by
  rw [replace,ite_eq_right i]

public lemma replace_inverse (h : a ∈ M) (l : b ∈ M)
    (k : ∀ z, H z ∈ body b ↔ z ∈ body a) :
    LeftInverse (replace b a H.symm) (replace a b H) := by
  intro z
  by_cases e : z ∈ body a
  · rw [agree b H e,agree a H.symm ((k _).mpr e),H.symm_apply_apply]
  rw [away b H e,away a H.symm (exterior l (parameter h e)),
    Backward.Tube.Slice.inverse l (parameter h e),invert h e]

public lemma Match.analytic (v : Match a b H) :
    AnalyticOnNhd ℂ (replace a b H) (body a)ᶜ := by
  intro z m
  apply ((slice_analytic v.right _ (parameter v.left m)).comp
    (Backward.Tube.Slice.analytic v.left m)).congr
  filter_upwards [(body_compact v.left).isClosed.isOpen_compl.eventually_mem m] with t n
  rw [comp_apply,replace,ite_eq_right n]

public lemma Match.continuous (v : Match a b H) : Continuous (replace a b H) := by
  obtain ⟨A,p,g⟩ := v.relative
  rw [continuous_iff_continuousAt]
  intro x
  by_cases i : x ∈ body a
  · apply Metric.tendsto_nhds.mpr
    intro ε u
    filter_upwards [Metric.tendsto_nhds.mp (H.continuous.continuousAt (x:=x)).tendsto
      (ε/(A+1)) (by positivity)] with z k
    rw [agree b H i]
    have q := (lt_div_iff₀ (by positivity : 0 < A+1)).mp k
    exact (dist_triangle _ (H z) _).trans_lt (by linarith [g z x i])
  exact (v.analytic _ i).continuousAt

public lemma Match.proper (v : Match a b H) : IsProperMap (replace a b H) := by
  obtain ⟨B,k⟩ := v.bounded
  obtain ⟨D,_,g⟩ := displacement v.left v.right k
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨v.continuous,?_⟩
  rw [← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro t
  filter_upwards [(Filter.tendsto_atTop.mp (tendsto_norm_cobounded_atTop (E:=ℂ))) (t+D)] with z e
  have i := norm_sub_le (replace a b H z) (replace a b H z-z)
  rw [sub_sub_cancel] at i
  linarith [g z]

public lemma Match.realize (v : Match a b H) :
    ∃ G : ℂ ≃ₜ ℂ, (G : ℂ → ℂ) = replace a b H := by
  let e : ℂ ≃ ℂ := ⟨replace a b H,replace b a H.symm,
    replace_inverse v.left v.right v.carries,replace_inverse v.right v.left v.back⟩
  exact ⟨e.toHomeomorphOfContinuousClosed v.continuous v.proper.isClosedMap,rfl⟩

public theorem Match.equation (v : Match a b H) (z : ℂ) :
    replace a b H (quad a z) = quad b (replace a b H z) := by
  by_cases i : z ∈ body a
  · obtain ⟨U,_,j,q⟩ := v.near
    have k := q _ (j ((v.carries z).mpr i))
    rw [H.symm_apply_apply] at k
    have m : quad a z ∈ body a := Julia.forward i 1
    rw [replace,ite_eq_left m,replace,ite_eq_left i,← k,H.apply_symm_apply]
  have m := parameter v.left i
  have d := ext_power v.left m
  rw [invert v.left i] at d
  rw [d,replace,ite_eq_right (exterior v.left (ann_square m)),
    Backward.Tube.Slice.inverse v.left (ann_square m),replace,ite_eq_right i,
    ext_power v.right m]

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
