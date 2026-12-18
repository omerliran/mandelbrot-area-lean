module

public import MandelbrotArea.PerturbHarnack
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Holomorphic motion of the attracting locus and distance distortion
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Atlas
variable (A : Atlas T)

public abbrev Label := ↑components × ball (0:ℂ) 1

@[expose] public def loc (i : Label) (e : ℂ) := (A.label i.1).g e i.2.val

public lemma part_mem (i : Label) (e : ℂ) : A.loc i e ∈ A.part e i.1 :=
  ⟨i.2.val,i.2.property,rfl⟩

public lemma separate (l : ‖e‖ < 1) : Injective (fun i ↦ A.loc i e) := by
  rintro ⟨U,v⟩ ⟨V,w⟩ h
  change A.loc (U,v) e = A.loc (V,w) e at h
  by_cases u : U = V
  · subst V
    exact Prod.ext rfl (Subtype.ext ((A.label U).inj l v.property w.property h))
  exact False.elim (disjoint_left.mp (A.disjoint l u)
    (A.part_mem (U,v) e) (h.symm ▸ A.part_mem (V,w) e))

public lemma loc_analytic (i : Label) : AnalyticOnNhd ℂ (A.loc i) (ball 0 1) := by
  intro z hz
  have p : (z,i.2.val) ∈ bidisk :=
    in_bidisk.mpr ⟨mem_ball_zero_iff.mp hz,mem_ball_zero_iff.mp i.2.property⟩
  exact ((A.label i.1).analytic _ p).comp_of_eq
    (show AnalyticAt ℂ (fun t ↦ (t,i.2.val)) z from analyticAt_id.prod analyticAt_const) rfl

public lemma loc_size (i : Label) (l : ‖e‖ < 1) : ‖A.loc i e‖ ≤ 4 :=
  mem_closedBall_zero_iff.mp (A.bound l _ (A.part_mem i e))

public lemma loc_range (e : ℂ) :
    range (fun i ↦ A.loc i e) = ⋃ U, A.part e U := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩;exact mem_iUnion.mpr ⟨_,A.part_mem i e⟩
  intro h
  obtain ⟨U,w,p,rfl⟩ := mem_iUnion.mp h
  exact ⟨(U,⟨w,p⟩),rfl⟩

public lemma starts : range (fun i ↦ A.loc i 0) = attracting := by
  simp only [A.loc_range,part,A.source,components_cover]

public lemma estimate {f h : ℂ → ℂ} (l : ‖e‖ < 1)
    (af : AnalyticOnNhd ℂ f (ball 0 1)) (ah : AnalyticOnNhd ℂ h (ball 0 1))
    (bf : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 4) (bh : ∀ z, ‖z‖ < 1 → ‖h z‖ ≤ 4)
    (s : ∀ z ∈ ball (0:ℂ) 1, f z - h z ≠ 0) :
    (dist (f e) (h e)/16) ^ (1+‖e‖) ≤
      (dist (f 0) (h 0)/16) ^ (1-‖e‖) ∧
    (dist (f 0) (h 0)/16) ^ (1+‖e‖) ≤
      (dist (f e) (h e)/16) ^ (1-‖e‖) := by
  let g := fun z ↦ (f z - h z)⁻¹
  have a : AnalyticOnNhd ℂ g (ball 0 1) := fun z t ↦
    ((af z t).sub (ah z t)).inv (s z t)
  have m (z) (t : z ∈ ball (0:ℂ) 1) : 1 < 16*‖g z‖ := by
    have r := mem_ball_zero_iff.mp t
    unfold g
    rw [norm_inv,← div_eq_mul_inv,one_lt_div (norm_pos_iff.mpr (s z t))]
    exact (norm_sub_le _ _).trans_lt (by linarith only [bf z r,bh z r])
  have y := log_estimate a (by norm_num) m l
  have u (z) (t : z ∈ ball (0:ℂ) 1) :
      0 < dist (f z) (h z)/16 := by
    rw [dist_eq_norm];exact div_pos (norm_pos_iff.mpr (s z t)) (by norm_num)
  have v (z : ℂ) : Real.log (16*‖g z‖) = -Real.log (dist (f z) (h z)/16) := by
    unfold g;rw [norm_inv,← div_eq_mul_inv,dist_eq_norm,← Real.log_inv,inv_div]
  rw [v,v] at y
  simp only [Real.rpow_def_of_pos (u _ (mem_ball_zero_iff.mpr l)),
    Real.rpow_def_of_pos (u 0 (mem_ball_self one_pos)),Real.exp_le_exp]
  constructor <;> linarith only [y]

public lemma motion (i j : Label) (l : ‖e‖ < 1) :
    (dist (A.loc i e) (A.loc j e)/16) ^ (1+‖e‖) ≤
      (dist (A.loc i 0) (A.loc j 0)/16) ^ (1-‖e‖) ∧
    (dist (A.loc i 0) (A.loc j 0)/16) ^ (1+‖e‖) ≤
      (dist (A.loc i e) (A.loc j e)/16) ^ (1-‖e‖) := by
  by_cases h : i = j
  · subst j;simp only [dist_self,zero_div,Real.zero_rpow (sub_pos.mpr l).ne',
      Real.zero_rpow (show 1+‖e‖ ≠ 0 by positivity),le_refl,and_self]
  have s (z) (t : z ∈ ball (0:ℂ) 1) : A.loc i z - A.loc j z ≠ 0 :=
    sub_ne_zero.mpr ((A.separate (mem_ball_zero_iff.mp t)).ne h)
  exact estimate l (A.loc_analytic i) (A.loc_analytic j)
    (fun _ ↦ A.loc_size i) (fun _ ↦ A.loc_size j) s

end Atlas

end
end MandelbrotArea.Periods.Perturbation
