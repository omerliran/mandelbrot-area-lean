module

public import MandelbrotArea.PlaneExteriorBuffer
public import MandelbrotArea.SurgeryHarnack
public import MandelbrotArea.SurgeryFlowMetric
public import MandelbrotArea.DiskIndexLift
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
# Removing the constant ambiguity from the logarithmic doubling law
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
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

@[expose] public def band (r : ℝ) := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}

public lemma band_preconnected (p : 0 < r) : IsPreconnected (band r) := by
  let S := {x : ℂ | Real.log r < x.re} ∩ {x : ℂ | x.re < 0}
  have t : Convex ℝ S := (convex_halfSpace_gt Complex.reLm.isLinear _).inter
    (convex_halfSpace_lt Complex.reLm.isLinear _)
  have e : exp '' S = band r := by
    ext z
    constructor
    · rintro ⟨w,i,rfl⟩
      rw [band,mem_ofPred_eq,Complex.norm_exp,← Real.log_lt_iff_lt_exp p,Real.exp_lt_one_iff]
      exact i
    intro i
    have d := p.trans i.1
    refine ⟨Complex.log z,?_,Complex.exp_log (norm_pos_iff.mp d)⟩
    simp only [S,mem_inter_iff,mem_ofPred_eq,Complex.log_re]
    exact ⟨Real.log_lt_log p i.1,Real.log_neg d i.2⟩
  rw [← e]
  exact t.isPreconnected.image _ Complex.continuous_exp.continuousOn

public lemma ann_square (h : z ∈ ann) : z^2 ∈ ann := by
  rw [Backward.Tube.Slice.ann,mem_ofPred_eq,norm_pow]
  exact ⟨pow_pos h.1 _,pow_lt_one₀ h.1.le h.2 (by decide)⟩

public lemma band_sub (p : 0 < r) : band r ⊆ ann :=
  fun _ h ↦ ⟨p.trans h.1,h.2⟩

public lemma ann_sub : ann ⊆ ball (0:ℂ) 1 := fun _ h ↦ mem_ball_zero_iff.mpr h.2

/-- A continuous logarithm of the ratio may initially have a constant
defect. Normalize by *adding* this defect, keeping the exponential. -/
public lemma exact_lift (p : 0 < r) (l : r < 1) (a : ContinuousOn g ann)
    (u : ∀ z ∈ band r, exp (g (z^2)) = exp (g z)^2) :
    ∃ L : ℂ → ℂ, ContinuousOn L ann ∧ (∀ z ∈ ann, exp (L z) = exp (g z)) ∧
      ∀ z ∈ band r, L (z^2) = 2*L z := by
  let d := fun z : ℂ ↦ g (z^2)-2*g z
  have m : ContinuousOn d (band r) :=
    (a.comp (continuous_id.pow 2).continuousOn (fun _ h ↦ ann_square (band_sub p h))).sub
      (continuousOn_const.mul (a.mono (band_sub p)))
  have e (z) (b : z ∈ band r) : exp (d z) = 1 := by
    have h := Complex.exp_nat_mul (g z) 2
    norm_num at h
    exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp ((u _ b).trans h.symm)
  obtain ⟨t,h,k⟩ := exists_between l
  let x : ℂ := t
  have b : x ∈ band r := by
    simpa only [band,mem_ofPred_eq,x,Complex.norm_real,Real.norm_of_nonneg (p.trans h).le]
      using And.intro h k
  have q : EqOn d (fun _ ↦ d x) (band r) := by
    apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn (band_preconnected p)
      m continuousOn_const _ b rfl
    exact fun z i ↦ Subtype.ext ((e _ i).trans (e x b).symm)
  refine ⟨fun z ↦ g z + d x,a.add continuousOn_const,?_,?_⟩
  · intro z _
    rw [Complex.exp_add,e _ b,mul_one]
  intro z i
  have v : g (z^2) - 2*g z = d x := q i
  linear_combination v

public lemma log_lift (p : 0 < r) (l : r < 1) (s : MapsTo f ann ann)
    (v : DiskIndex.Logged g (ball 0 1)) (q : ∀ z ∈ ann, g z = z / f z)
    (d : ∀ z ∈ band r, f (z^2) = (f z)^2) :
    ∃ L : ℂ → ℂ, ContinuousOn L ann ∧ (∀ z ∈ ann, exp (L z) * f z = z) ∧
      ∀ z ∈ band r, L (z^2) = 2*L z := by
  obtain ⟨G,b,e⟩ := v
  have j (z) (i : z ∈ ann) : exp (G z) = z / f z := (e _ (ann_sub i)).trans (q _ i)
  have a (z) (i : z ∈ band r) : exp (G (z^2)) = exp (G z)^2 := by
    have h := band_sub p i
    rw [j _ (ann_square h),j _ h,d z i,div_pow]
  obtain ⟨L,y,h,w⟩ := exact_lift p l (b.mono ann_sub) a
  refine ⟨L,y,fun z i ↦ ?_,w⟩
  rw [h _ i,j _ i,div_mul_cancel₀ _ (norm_pos_iff.mp (s i).1)]

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
