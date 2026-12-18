module

public import MandelbrotArea.LocalCubicLapDistortion
public import MandelbrotArea.RimReturnGapFence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Ray.Schwarz.Mobius

/-!
# An explicit round disk avoiding every precritical point
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

open scoped ComplexConjugate

private lemma symmetry (x y : ℂ) : ‖mobius x y‖ = ‖mobius y x‖ := by
  have e : ‖1 - conj x * y‖ = ‖1 - conj y * x‖ := by
    rw [← RCLike.norm_conj (1 - conj x * y),map_sub,map_one,map_mul,starRingEnd_self_apply,mul_comm]
  rw [mobius_def,mobius_def,norm_div,norm_div,norm_sub_rev,e]

public lemma round (a : w ∈ disk) : ball (0:ℂ) (‖w‖/3) ⊆ window w := by
  intro z b
  have v := mem_ball_zero_iff.mp a
  have t := mem_ball_zero_iff.mp (disk_square a)
  have x := mem_ball_zero_iff.mp b
  have d : ‖z‖ < 1 := by linarith only [v,x]
  refine ⟨mem_ball_zero_iff.mpr d,?_⟩
  by_contra! h
  have k := Surgery.Flow.radial (norm_mobius_lt_one t d) t
  rw [symmetry (mobius _ _),mobius_mobius t d,norm_pow] at k
  have l : ‖w‖ ≤ ‖z‖*(1+‖w‖+‖w‖^2) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr v)
    linarith only [h,k,mul_le_mul_of_nonneg_left h (show 0 ≤ ‖z‖*‖w‖^2 by positivity)]
  linarith only [l,x,mul_le_mul_of_nonneg_left
    (show 1+‖w‖+‖w‖^2 ≤ 3 by linarith only [v,pow_le_one₀ (norm_nonneg w) v.le (n:=2)])
    (norm_nonneg z)]

public lemma omit_root (h : Pull c p n U V φ ψ w) (z₀ : z ∈ ball 0 (‖w‖/3))
    (m : ℕ) : track c n U ψ m z ≠ 0 := by
  intro e
  have l := (round h.inside z₀).1
  have y := h.toCharts.track_analytic (m+1) _ l
  have u := ((injective h (m+1)).mono (round h.inside)).deriv_ne_zero isOpen_ball z₀ y
  have g : track c n U ψ (m+1) = quad c ∘ track c n U ψ m := by
    funext x
    simp only [track,comp_apply,iterate_succ_apply']
  rw [g,deriv_comp _ (quad_deriv _ _).differentiableAt
    (h.toCharts.track_analytic _ _ l).differentiableAt,e,(quad_deriv _ _).deriv,
    mul_zero,zero_mul] at u
  exact u rfl

public lemma avoid (h : Pull c p n U V φ ψ w) (r : (quad c)^[i] x = 0) :
    ‖w‖*‖deriv (tailChart c n U ψ) 0‖ ≤ 12*dist x c := by
  by_contra! l
  have s : ball (0:ℂ) (‖w‖/3) ⊆ disk := fun _ b ↦ (round h.inside b).1
  obtain ⟨z,v,e⟩ := koebe_quarter' (h.toCharts.tail_analytic.mono s) (h.toCharts.tail_inj.mono s)
    (show x ∈ _ from mem_ball.mpr (by rw [h.toCharts.tail_zero]; linarith only [l]))
  apply omit_root h v i
  rw [track,comp_apply,e,r]

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
