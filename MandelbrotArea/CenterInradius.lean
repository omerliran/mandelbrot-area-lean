module

public import MandelbrotArea.MultiplierSchwarz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact agreement of the two inradii

A disk centered at a center and contained in M is contained in the
corresponding attracting component. Compact subdisks of the multiplier
uniformization prevent the disk from crossing the component boundary.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

variable (b : ↑centers)

public lemma branch_onto :
    (inverseBranch b).g '' ball 0 1 = (componentOf b).val :=
  (inverseBranch b).onto (center_mem b) (Nat.sub_add_cancel (period_pos _)).symm

public theorem center_disk (v : ball b.val r ⊆ M) :
    ball b.val r ⊆ (componentOf b).val := by
  intro x hx
  let s := dist x b.val
  have l : s < r := mem_ball.mp hx
  have h : 0 ≤ s := dist_nonneg
  have p := h.trans_lt l
  let K := (inverseBranch b).g '' closedBall 0 (s/r)
  have sub : closedBall (0:ℂ) (s/r) ⊆ ball 0 1 := closedBall_subset_ball ((div_lt_one p).mpr l)
  have u : K ⊆ (componentOf b).val :=
    (image_mono sub).trans ((inverseBranch b).image (center_mem b))
  have cp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((inverseBranch b).analytic.continuousOn.mono sub)
  have y : closedBall b.val s ∩ (componentOf b).val ⊆ K := by
    rintro z ⟨m,t⟩
    rw [← branch_onto b] at t
    obtain ⟨w,hw,rfl⟩ := t
    have g := parameter_bound b v hw (closedBall_subset_ball l m)
    exact ⟨w,mem_closedBall_zero_iff.mpr (g.trans (div_le_div_of_nonneg_right
      (mem_closedBall.mp m) p.le)),rfl⟩
  by_contra e
  obtain ⟨z,f,i,j⟩ := (convex_closedBall b.val s).isPreconnected (componentOf b).val Kᶜ
    (component_open (componentOf b).property) cp.isClosed.isOpen_compl
    (fun w _ ↦ or_iff_not_imp_left.mpr fun d f ↦ d (u f))
    ⟨b.val,mem_closedBall_self h,center_mem b⟩ ⟨x,mem_closedBall.mpr le_rfl,fun t ↦ e (u t)⟩
  exact j (y ⟨f,i⟩)

public lemma disk_le (v : ball b.val r ⊆ M) (m : c ∉ (componentOf b).val) :
    r ≤ dist b.val c := by
  rw [dist_comm]
  exact le_of_not_gt fun g ↦ m (center_disk b v (mem_ball.mpr g))

@[expose] public def inradius (b : ↑centers) := infDist b.val Mᶜ

public theorem nearest :
    ∃ z ∈ frontier M, inradius b = dist b.val z := by
  have cp : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  exact cp.exists_mem_frontier_infDist_compl_eq_dist (component_sub _ (center_mem b))

public lemma exterior : (Mᶜ : Set ℂ).Nonempty := by
  refine ⟨3,fun h ↦ ?_⟩
  have t := critical_bound h 0
  norm_num [critical] at t

public theorem exact_disk : inradius b = infDist b.val (componentOf b).valᶜ :=
  le_antisymm ((le_infDist (exterior.mono (compl_subset_compl.mpr (component_sub _)))).mpr
    (fun _ h ↦ disk_le b ball_infDist_compl_subset h))
      (infDist_le_infDist_of_subset (compl_subset_compl.mpr (component_sub _)) exterior)

public theorem inradius_le (k : ℕ) : inradius b ≤ radius b k := by
  obtain ⟨z,t,s⟩ := closest b k
  rw [s,dist_comm]
  exact disk_le b ball_infDist_compl_subset (outside b t)

public theorem inradius_lower :
    1/4 ≤ inradius b * unitScale b := by
  have v := scale_pos b
  have l : 1/(4 * unitScale b) ≤ inradius b := (le_infDist exterior).mpr fun c m ↦ by
    rw [dist_comm]
    exact le_of_not_gt fun g ↦ m (component_sub _ ((inverseBranch b).inner_disk
      (center_mem b) (mem_ball.mpr g)))
  linarith [(div_le_iff₀ (by positivity : 0 < 4 * unitScale b)).mp l]

public lemma inradius_pos : 0 < inradius b :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (inradius_lower b)) (scale_pos b).le

public theorem inradius_upper : inradius b * unitScale b ≤ 1 := by
  let f := inverseBranch b
  have t := (f.analytic 0 (mem_ball_self one_pos)).differentiableAt
  have h : inradius b ≤ ‖deriv f.g 0‖ := by
    have l : ∀ᶠ z in 𝓝 (0:ℂ), f.g z ∈ ball b.val (inradius b) :=
      t.continuousAt (isOpen_ball.mem_nhds (by rw [f.center]; exact mem_ball_self (inradius_pos b)))
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp t.hasDerivAt).norm ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds l, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.eventually_mem
        (mem_ball_self (x := (0:ℂ)) one_pos))] with z hz he hy
    have m := parameter_bound b (r := inradius b) ball_infDist_compl_subset hy hz
    rw [slope_def_field, sub_zero,norm_div,f.center,← dist_eq_norm,
      le_div_iff₀ (norm_pos_iff.mpr (show z ≠ 0 from he)),mul_comm]
    exact (le_div_iff₀ (inradius_pos b)).mp m
  rw [eq_inv_of_mul_eq_one_right f.derivative,norm_inv,← unitScale,← one_div] at h
  exact (le_div_iff₀ (scale_pos b)).mp h

end
end MandelbrotArea.Periods.ReturnRatio
