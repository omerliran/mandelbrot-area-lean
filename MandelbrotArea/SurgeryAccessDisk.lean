module

public import MandelbrotArea.SurgeryAccess
public import MandelbrotArea.OrbitContact
import Ray.Schwarz.Mobius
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
# Uniform access from any derivative tail region
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

public theorem access_charts (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1)
    (h : ∃ᶠ n in atTop, ∃ V, Access c V n s B) :
    {V | Distortion.Chart c V (1/(4*(B/(1-s)^2))) (16*π)}.Infinite := by
  intro t
  obtain ⟨_,⟨V,v⟩,y⟩ := (h.and_eventually
    ((t.eventually_all (p:=fun V n ↦ ¬ Access c V n s B)).mpr
      (fun V _ ↦ no_fixed u V b l))).exists
  exact y V (v.chart u (one_pos.trans_le b) l) v

public theorem access_coverage (u : c ∉ attracting) (b : 1 ≤ B) (l : s < 1)
    (h : ∃ᶠ n in atTop, ∃ V, Access c V n s B) : Ample c := by
  have p := div_pos (one_pos.trans_le b) (pow_pos (sub_pos.mpr l) 2)
  apply infinite_scores (c:=c) (pow_pos p 2)
  intro t
  obtain ⟨_,⟨V,v⟩,y⟩ := (h.and_eventually
    ((t.eventually_all (p:=fun V n ↦ ¬ Access c V n s B)).mpr
      (fun V _ ↦ no_fixed u V b l))).exists
  exact y V (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
    (v.score (one_pos.trans_le b).le l) 2) v

public lemma center_of_vanishing (h : dyn x n = 0) :
    ∃ V : ↑components, (central V).val = x ∧ period V ≤ n := by
  induction n with
  | zero => exact (one_ne_zero h).elim
  | succ n ih =>
    rw [dyn_succ,mul_eq_zero,mul_eq_zero] at h
    rcases h with (w|w)|w
    · exact (two_ne_zero w).elim
    · obtain ⟨V,e,d⟩ := LocalSize.hit w
      exact ⟨V,e,Nat.le_of_dvd (Nat.succ_pos _) d⟩
    obtain ⟨V,e,d⟩ := ih w
    exact ⟨V,e,Nat.le_succ_of_le d⟩

/-- A simple parameter-domain sufficient condition at a single time.
The period of the center need not divide the time. -/
public theorem access_disk (b : 1 ≤ B) (l : s < t) (v : t < 1)
    (a : AnalyticOnNhd ℂ f (ball 0 1)) (i : InjOn f (ball 0 1)) (p : f 0 = c)
    (u : MapsTo f (ball 0 1) (tailRegion n B)) (d : ‖w‖ < s)
    (h : dyn (f w) n = 0) : ∃ V, Access c V n (s/t) B := by
  obtain ⟨V,y,e⟩ := center_of_vanishing h
  have o := (norm_nonneg w).trans_lt (d.trans l)
  let m := fun z : ℂ ↦ (t:ℂ)*z
  have q : MapsTo m (closedBall 0 1) (ball 0 1) := by
    intro z k
    rw [mem_closedBall,dist_zero_right] at k
    rw [mem_ball_zero_iff]
    unfold m
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg o.le]
    exact (mul_le_of_le_one_right o.le k).trans_lt v
  have j := d.trans (l.trans v)
  let g := mobius w ∘ m
  have r : MapsTo g (closedBall 0 1) (ball 0 1) := (mapsTo_mobius j).comp q
  have z : AnalyticOnNhd ℂ (f ∘ g) (closedBall 0 1) := by
    intro x k
    have k₁ := mem_ball_zero_iff.mp (q k)
    have z₁ : AnalyticAt ℂ m x := analyticAt_const.mul analyticAt_id
    have z₂ := (contDiffAt_mobius (n:=⊤) j k₁).analyticAt
    exact (a _ (r k)).comp (z₂.comp z₁)
  have z₀ : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.ne'
  have q₁ : Injective m := fun _ _ h ↦ mul_left_cancel₀ z₀ h
  refine ⟨V,e,f ∘ g,w/t,z,i.comp ((injOn_mobius j).comp q₁.injOn
    (q.mono_left ball_subset_closedBall)) (r.mono_left ball_subset_closedBall),?_,?_,?_,?_⟩
  · simp [g,m,y]
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg o.le]
    exact div_lt_div_of_pos_right d o
  · simp [g,m,mul_div_cancel₀ _ z₀,p]
  have k : AnalyticOnNhd ℂ (tail n (n%period V) ∘ (f ∘ g)) (closedBall 0 1) :=
    fun _ y ↦ (tail_analytic _ _ _).comp (z _ y)
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (k.continuousOn.norm.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  rw [abs_one]
  intro x k
  have w := u (r (sphere_subset_closedBall k)) _ (Nat.mod_le n (period V))
  exact w.trans (by simpa only [pow_one] using
    pow_le_pow_right₀ b (show 1 ≤ n/period V from Nat.div_pos e (period_pos V)))

end
end MandelbrotArea.Periods.Surgery
