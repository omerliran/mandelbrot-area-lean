module

public import MandelbrotArea.SurgeryWindow
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Schwarz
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
# Uniform pullback area for normalized analytic maps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Projection

@[expose] public def strip (t : ℝ) : Set ℂ := ball 0 4 \ ball 0 t

public lemma strip_measurable (t : ℝ) : MeasurableSet (strip t) :=
  measurableSet_ball.diff measurableSet_ball

@[expose] public def window (f : ℂ → ℂ) (v : ℂ) (s : ℝ) :=
  ball (0:ℂ) 4 ∩ f ⁻¹' ball v (s*(1-‖v‖))

public lemma open_window (u : Projection f) (v : ℂ) (s : ℝ) : IsOpen (window f v s) :=
  u.analytic.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball

public lemma small (u : Projection f) (v : ℂ) (s : ℝ) :
    window f v s ⊆ strip (max 0 (4-4*(1+s)*(1-‖v‖))) := by
  intro x m
  have e := mem_ball.mp (show f x ∈ ball v (s*(1-‖v‖)) from m.2)
  refine ⟨m.1,fun d ↦ ?_⟩
  have b := norm_sub_norm_le v (f x)
  rw [← dist_eq_norm,dist_comm] at b
  have t : 4-4*(1+s)*(1-‖v‖) ≤ ‖x‖ := by linarith [u.schwarz m.1]
  exact (max_le (norm_nonneg _) t).not_gt (mem_ball_zero_iff.mp d)

public lemma mean (u : Projection f) (h : ‖v‖ < 1) (p : 0 ≤ t) (q : t ≤ 4) :
    (∫ x in strip t, (weightAt v (f x)).re) = (16-t^2)*π := by
  have a := u.weight h
  have b := u.weight_norm h
  have i : IntegrableOn (fun x ↦ (weightAt v (f x)).re) (ball 0 4) :=
    (Mean.integrable a.continuousOn b).re
  have e : (weightAt v ∘ f) 0 = 1 := by simp [weightAt,u.zero]
  have r := ball_subset_ball (x:=(0:ℂ)) q
  rw [strip,setIntegral_sdiff measurableSet_ball i r]
  change (∫ x in ball 0 4, ((weightAt v ∘ f) x).re) -
    (∫ x in ball 0 t, ((weightAt v ∘ f) x).re) = _
  rw [Mean.real (by norm_num) a b e,Mean.real p (a.mono r) (fun z m ↦ b z (r m)) e]
  ring

public lemma area_by_mean (u : Projection f) (h : ‖v‖ < 1) (p : 0 ≤ t) (q : t ≤ 4)
    (z : window f v s ⊆ strip t) :
    volume.real (window f v s) ≤ ((2+s)^2*(1-‖v‖)) * ((16-t^2)*π) := by
  let G := fun x ↦ (weightAt v (f x)).re
  have k : 0 ≤ (2+s)^2*(1-‖v‖) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le)
  have i : IntegrableOn G (ball 0 4) :=
    (Mean.integrable (u.weight h).continuousOn (u.weight_norm h)).re
  have pG : 0 ≤ᵐ[volume.restrict (strip t)] G :=
    (ae_restrict_iff' (strip_measurable t)).mpr (Eventually.of_forall fun x b ↦
      (weight_pos h (mem_ball_zero_iff.mp (u.into b.1))).le)
  have a := setIntegral_mono_set (i.mono_set (show strip t ⊆ _ from sdiff_subset)) pG
    (Eventually.of_forall (show ∀ x, x ∈ window f v s → x ∈ strip t from fun _ d ↦ z d))
  have b : IntegrableOn (fun _ ↦ (1:ℝ)) (window f v s) :=
    integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have e := setIntegral_mono_on b (Integrable.const_mul
    (i.mono_set (show window f v s ⊆ _ from inter_subset_left)) ((2+s)^2*(1-‖v‖)))
    (u.open_window v s).measurableSet (fun x m ↦ detects h
      (mem_ball_zero_iff.mp (u.into m.1)) (mem_ball.mp (show f x ∈ ball v _ from m.2)).le)
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at e
  rw [← u.mean h p q]
  exact e.trans (mul_le_mul_of_nonneg_left a k)

/-- A Euclidean neighborhood at a mark's boundary scale pulls back to
area of that scale squared, under any holomorphic projection fixing zero.
No univalence or finite valence is necessary. -/
public theorem area (u : Projection f) (h : ‖v‖ < 1) (e : 0 ≤ s) :
    volume.real (window f v s) ≤
      (32*π*(1+s)*(2+s)^2)*(1-‖v‖)^2 := by
  let t := max 0 (4-4*(1+s)*(1-‖v‖))
  have b := sub_pos.mpr h
  have p : 0 ≤ t := le_max_left _ _
  have q : t ≤ 4 := max_le (by norm_num) (sub_le_self _ (by positivity))
  have l : 4-4*(1+s)*(1-‖v‖) ≤ t := le_max_right _ _
  have z : 16-t^2 ≤ 32*(1+s)*(1-‖v‖) := by linarith only [sq_nonneg (4-t),l]
  refine (u.area_by_mean h p q (u.small _ _)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right z Real.pi_pos.le) (by positivity :
      0 ≤ (2+s)^2*(1-‖v‖))) ?_
  exact le_of_eq (by ring)

public lemma estimate (u : Projection f) (h : ‖v‖ < 1) (e : 0 ≤ s) (r : ℝ) :
    Estimate r ((window f v s).indicator (fun _ ↦ 1))
      ((32*π*(1+s)*(2+s)^2)*(1-‖v‖)^2) :=
  Estimate.patch _ (u.open_window v s).measurableSet
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne) (u.area h e)

end Projection

end
end MandelbrotArea.Periods.Surgery
