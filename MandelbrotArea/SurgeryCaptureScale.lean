module

public import MandelbrotArea.SurgeryCaptureNormalize
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Scaling an invariant conformal disk and detecting a critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Large

variable (d : Large c p n g U)
include d

public lemma scale (b : 0 < r) (h : r ≤ 1) :
    ∃ f, BasinDisk c p n f (g '' ball 0 r) ∧ ‖deriv f 0‖ = r*‖deriv g 0‖ := by
  let u := fun z : ℂ ↦ (r:ℂ)*z
  have v : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b.ne'
  have a : AnalyticOnNhd ℂ u Renorm.disk := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have i : BijOn u Renorm.disk (ball 0 r) := by
    refine ⟨fun z k ↦ ?_,fun _ _ _ _ e ↦ mul_left_cancel₀ v e,fun z k ↦ ?_⟩
    · rw [mem_ball_zero_iff,show u z = _ from rfl,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg b.le]
      exact mul_lt_of_lt_one_right b (mem_ball_zero_iff.mp k)
    exact ⟨z/(r:ℂ),mem_ball_zero_iff.mpr (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.le,div_lt_one b]
      exact mem_ball_zero_iff.mp k),mul_div_cancel₀ _ v⟩
  have j : ball (0:ℂ) r ⊆ Renorm.disk := ball_subset_ball h
  have m := i.mapsTo.mono_right j
  have e : u 0 = 0 := mul_zero _
  have t : DiskMap (g ∘ u) (g '' ball 0 r) :=
    DiskMap.of_bij (fun _ l ↦ (d.chart.analytic _ (m l)).comp (a _ l))
      ((d.chart.bij.injOn.mono j).bijOn_image.comp i)
  refine ⟨_,⟨t,by rw [comp_apply,e,d.at_zero],d.stable_inner h,?_⟩,?_⟩
  · rintro _ ⟨z,k,rfl⟩
    exact d.basin _ (d.chart.bij.mapsTo (j k))
  have w : deriv u 0 = (r:ℂ) := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)).deriv
  rw [deriv_comp _ (d.chart.analytic _ (m Charts.center_mem)).differentiableAt
    (a _ Charts.center_mem).differentiableAt,e,w,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg b.le,mul_comm]

public theorem hit (h : r ≤ 1) (j : 2*‖mulAt c p (n+1)‖^k < r) :
    ∃ i < (n+1)*k, critical i c ∈ g '' ball 0 r := by
  by_contra! v
  obtain ⟨f,b,e⟩ := d.scale (by linarith only [j,pow_nonneg (norm_nonneg (mulAt c p (n+1))) k]) h
  obtain ⟨y,W,l,t⟩ := inverse b d.phase (by rwa [b.chart.bij.image_eq])
  have q := mul_le_mul_of_nonneg_left (d.bound y W l)
    (pow_nonneg (norm_nonneg (mulAt c p (n+1))) k)
  linarith only [t,e,q,mul_lt_mul_of_pos_right j d.pos]

end Large

end Capture

end
end MandelbrotArea.Periods.Surgery
