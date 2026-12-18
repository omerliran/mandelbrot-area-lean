module

public import MandelbrotArea.BranchedDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A common derivative estimate for both inverse charts

The derivatives of the linear and quadratic normal forms at one
half coincide. Their images at that coordinate miss the entire
postcritical orbit.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

namespace Sheet

variable (s : Sheet c y n r g d)
include s

public lemma within {w : ℂ} (m : w ∈ disk) :
    dist (point c (g w) n) y = r * ‖w‖^d := by
  rw [s.solves _ m,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg s.pos.le]

public lemma half (w : ℂ) (m : w ∈ disk)
    (v : point c (g w) n ∈ ball y (r/4)) : ‖w‖ ≤ 1/2 := by
  have k := mem_ball.mp v
  rw [s.within m,show r/4=r*(1/4) by ring] at k
  have a := lt_of_mul_lt_mul_left k s.pos.le
  rcases s.degree with rfl|rfl
  · rw [pow_one] at a; linarith
  · nlinarith

public lemma single (h : IsPreconnected S) (t : MapsTo (fun w ↦ point c w n) S (ball y (r/4)))
    (u : (S ∩ (g '' disk)).Nonempty) :
    S ⊆ g '' closedBall 0 (1/2) := by
  let H := closedBall (0:ℂ) (1/2)
  have b : H ⊆ disk := closedBall_subset_ball (by norm_num)
  have k : IsCompact (g '' H) := (isCompact_closedBall _ _).image_of_continuousOn
    (s.ana.continuousOn.mono b)
  have j : DiskMap g (g '' disk) := DiskMap.of_bij s.ana ⟨mapsTo_image _ _,s.inj,surjOn_image _ _⟩
  intro z hz
  by_contra v
  obtain ⟨x,hx,⟨w,hw,e⟩,d⟩ := h _ _ (j.openImage _ isOpen_ball Subset.rfl)
    k.isClosed.isOpen_compl (fun a ha ↦ or_iff_not_imp_left.mpr fun l m ↦ l (image_mono b m))
    u ⟨z,hz,v⟩
  subst x
  exact d ⟨_,mem_closedBall_zero_iff.mpr (s.half _ hw (t hx)),rfl⟩

public lemma slope :
    ‖mulAt c (g (1/2)) n‖ * ‖deriv g (1/2)‖ = r := by
  have p : (1/2:ℂ) ∈ disk := by norm_num [disk]
  have a := (state c (g (1/2)) n).2.comp (1/2) (s.ana _ p).differentiableAt.hasDerivAt
  have b : HasDerivAt (fun z ↦ y + (r:ℂ)*z^d) (r:ℂ) (1/2) := by
    apply ((((hasDerivAt_id' (1/2:ℂ)).fun_pow d).const_mul (r:ℂ)).const_add y).congr_deriv
    rcases s.degree with rfl|rfl <;> norm_num
  have v := congrArg norm (a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds p] with w hw using s.solves _ hw)))
  rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg s.pos.le] at v

public lemma bound {z : ℂ} (h : z ∈ g '' closedBall 0 (1/2)) :
    ‖z-g 0‖ ≤ 32 * ‖deriv g (1/2)‖ := by
  obtain ⟨w,m,rfl⟩ := h
  have j : ‖w‖ ≤ 1/2 := mem_closedBall_zero_iff.mp m
  have u := Univalent.growth s.ana s.inj (show ‖w‖ < 1 by linarith)
  have v := (Univalent.reverse_growth s.ana s.inj (z := 1/2) (by norm_num)).2
  rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at v
  apply u.trans
  rw [div_le_iff₀ (by nlinarith : 0 < (1-‖w‖)^2)]
  have t : 1/4 ≤ (1-‖w‖)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left t (norm_nonneg (deriv g (1/2))),
    mul_le_mul_of_nonneg_left j (norm_nonneg (deriv g 0))]

end Sheet

end
end MandelbrotArea.Periods.Renorm.Expansion
