module

public import MandelbrotArea.SurgeryMirror
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Area control on both sides of the unit circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Mirror

@[expose] public def inner (E : Set ℂ) := Renorm.disk ∩ inside ⁻¹' E

@[expose] public def outer (E : Set ℂ) := {x : ℂ | 1 < ‖x‖} ∩ outside ⁻¹' E

@[expose] public def both (E : Set ℂ) := inner E ∪ outer E

public lemma inner_open (u : IsOpen E) : IsOpen (inner E) :=
  ContinuousOn.isOpen_inter_preimage
    (fun x _ ↦ (inside_deriv x).continuousAt.continuousWithinAt) isOpen_ball u

public lemma nonzero (e : 1 < ‖x‖) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans e)

public lemma outer_open (u : IsOpen E) : IsOpen (outer E) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ m ↦ (outside_diff (nonzero m)).continuousAt.continuousWithinAt)
    (isOpen_lt continuous_const continuous_norm) u

public lemma both_open (u : IsOpen E) : IsOpen (both E) :=
  (inner_open u).union (outer_open u)

public lemma outer_small (h : ∀ x ∈ E, 15/4 ≤ ‖x‖) :
    outer E ⊆ ball (0:ℂ) 2 := by
  intro z m
  apply mem_ball_zero_iff.mpr
  exact lt_of_le_of_lt (exterior_bound m.1 (h _ m.2)) (by norm_num)

public lemma both_small (h : ∀ x ∈ E, 15/4 ≤ ‖x‖) :
    both E ⊆ ball (0:ℂ) 2 :=
  union_subset (inter_subset_left.trans (ball_subset_ball (by norm_num))) (outer_small h)

public lemma pullback (m : MeasurableSet S) (t : volume S ≠ ∞)
    (d : ∀ x ∈ S, DifferentiableAt ℝ f x) (i : InjOn f S) (b : MapsTo f S E)
    (v : volume E ≠ ∞) (q : ∀ x ∈ S, B ≤ |(fderiv ℝ f x).det|) :
    volume.real S * B ≤ volume.real E := by
  have h (x) (u : x ∈ S) : HasFDerivWithinAt f (fderiv ℝ f x) S x :=
    (d x u).hasFDerivAt.hasFDerivWithinAt
  have a := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m
    h i (fun _ ↦ (1:ℝ))).mp (integrableOn_const (measure_ne_top_of_subset b.image_subset v))
  have y := integral_image_eq_integral_abs_det_fderiv_smul volume m h i (fun _ ↦ (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at a y
  have w := setIntegral_mono_on (integrableOn_const t) a m q
  rw [setIntegral_const,smul_eq_mul,← y] at w
  exact w.trans (measureReal_mono b.image_subset v)

public theorem area (u : IsOpen E) (v : volume E ≠ ∞) (h : ∀ x ∈ E, 15/4 ≤ ‖x‖) :
    volume.real (both E) ≤ (3/16) * volume.real E := by
  have e : volume (inner E) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have l : volume (outer E) ≠ ∞ :=
    measure_ne_top_of_subset (outer_small h) measure_ball_lt_top.ne
  have a := pullback (f:=inside) (inner_open u).measurableSet e
    (fun x _ ↦ (inside_deriv x).differentiableAt.restrictScalars ℝ) inside_inj.injOn
    (show MapsTo inside (inner E) E from fun _ k ↦ k.2) v (fun x _ ↦ (inside_det x).ge)
  have b := pullback (f:=outside) (outer_open u).measurableSet l
    (fun _ b ↦ outside_diff (nonzero b.1)) outside_inj.injOn
    (show MapsTo outside (outer E) E from fun _ k ↦ k.2) v
    (fun _ k ↦ exterior_det k.1 (h _ k.2))
  exact (measureReal_union_le (μ:=volume) (inner E) (outer E)).trans
    (by linarith only [a,b])

end Mirror

namespace Run

variable (p : Run c R τ L)

public lemma small_mark (u : Budget C) (d : limit C ≤ L) (m : j ∈ p.cuts.indices) :
    (p.cuts.data j).margin ≤ 1/32 := by
  have l := (limit_pos u).trans_le d
  have z : (p.cuts.data j).margin^2 ≤ p.cuts.sum (fun _ v ↦ v.margin^2) :=
    Finset.single_le_sum (f:=fun j ↦ (p.cuts.data j).margin^2) (fun _ _ ↦ sq_nonneg _) m
  have a := p.history.margins p.first.pos u
  have b := (mul_le_mul_of_nonneg_left z l.le).trans a
  have y : (p.cuts.data j).margin^2 ≤ 1/2048 := by
    apply le_of_mul_le_mul_left _ l
    unfold limit at d
    linarith only [b,d]
  nlinarith

public lemma active_rim (u : Budget C) (d : limit C ≤ L) (m : j ∈ p.cuts.indices) :
    ∀ x ∈ p.active j, 15/4 ≤ ‖x‖ := by
  intro z a
  have b := (p.projection m).small _ _ (p.contained m a.1 a.2)
  have y := not_lt.mp (mt mem_ball_zero_iff.mpr b.2)
  have w := p.small_mark u d m
  unfold Step.margin at w
  exact le_trans (by linarith only [w]) ((le_max_right _ _).trans y)

@[expose] public def patch (j : ℕ) := Mirror.both (p.active j)

public theorem patch_area (u : Budget C) (d : limit C ≤ L) (m : j ∈ p.cuts.indices) :
    volume.real (p.patch j) ≤ (108*π)*(p.cuts.data j).margin^2 :=
  (Mirror.area (p.active_open _) (p.active_finite _) (p.active_rim u d m)).trans
    ((mul_le_mul_of_nonneg_left (p.area m) (by norm_num : 0 ≤ (3:ℝ)/16)).trans_eq
      (by ring))

end Run

end
end MandelbrotArea.Periods.Surgery
