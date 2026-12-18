module

public import MandelbrotArea.SurgeryShieldScale
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# A precritical companion of comparable norm
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


@[expose] public def factor (τ : ℝ) := (32/τ)^7

public lemma factor_large (a : 0 < τ) (b : τ ≤ 1) : 1 ≤ factor τ :=
  one_le_pow₀ ((one_le_div a).mpr (by linarith only [b]))

public lemma from_square (a : 0 < τ) (b : τ ≤ 1) (t : 0 ≤ P)
    (e : τ^6*L^2 ≤ 4096^2 * (16384*P^2)) : L ≤ factor τ*P := by
  rw [factor,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,← pow_mul]
  have j := pow_le_pow_of_le_one a.le b (show 6 ≤ 7*2 by decide)
  linarith only [e,mul_le_mul_of_nonneg_left j (sq_nonneg L),sq_nonneg P]

public lemma tail_size (d : Horizon.Model c p n U W φ ψ f w) :
    ‖deriv (tailChart c n U ψ) 0‖ ≤ 16384*‖p‖^2 := by
  have v := mem_ball_zero_iff.mp (disk_square d.inside)
  have l := Univalent.lower_growth d.toCharts.tail_analytic d.toCharts.tail_inj v
  rw [d.toCharts.tail_zero,d.toCharts.tail_value d.inside,d.src,quad,add_sub_cancel_right,
    norm_pow p,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at l
  have a : 1/4096 ≤ ‖w^2‖ := by
    rw [norm_pow]
    linarith only [pow_le_pow_left₀ (by norm_num) d.lower_w 2]
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖w^2‖)
    (show 1+‖w^2‖ ≤ 2 by linarith only [v]) 2
  linarith only [l,mul_le_mul_of_nonneg_left b (sq_nonneg ‖p‖),
    mul_le_mul_of_nonneg_left a (norm_nonneg (deriv (tailChart c n U ψ) 0))]

public theorem companion (a : ReturnJet.Phase c p n) (h : 1/32 ≤ ‖mulAt c p (n+1)‖) :
    ∃ y, (quad c)^[n+1] y = 0 ∧
      ‖p‖ ≤ factor (1-‖mulAt c p (n+1)‖)*‖y‖ ∧
      ‖y‖ ≤ factor (1-‖mulAt c p (n+1)‖)*‖p‖ := by
  obtain ⟨U,W,φ,ψ,f,w,d⟩ := Horizon.model a h
  obtain ⟨z,b,r,m⟩ := d.preimage
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (tailChart c n U ψ z-c) (by decide : 0 < 2)
  have j : dist (tailChart c n U ψ z) c = ‖y‖^2 := by rw [dist_eq_norm,← e,norm_pow]
  have t := sub_pos.mpr d.unit
  have u := sub_le_self (1:ℝ) (norm_nonneg (mulAt c p (n+1)))
  refine ⟨y,?_,?_,?_⟩
  · rw [iterate_succ_apply,quad,e,sub_add_cancel,m]
  · have k := pow_le_of_le_one t.le u (by decide : (3:ℕ) ≠ 0)
    have l := d.upper_w.trans (Fringe.defect (mem_ball_zero_iff.mp d.inside)).1
    have o := d.compare (disk_square d.inside) (by rw [norm_pow]; linarith only [l,k,t]) m
    rw [j,d.toCharts.tail_value d.inside,d.src,dist_eq_norm,quad,add_sub_cancel_right,
      norm_pow] at o
    apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans (factor_large t u)) (norm_nonneg y))
    rw [mul_pow]
    exact o.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (factor_large t u) (by decide))
      (sq_nonneg _))
  · have o := d.spread b r
    rw [j] at o
    exact from_square t u (norm_nonneg _) (o.trans
      (mul_le_mul_of_nonneg_left (tail_size d) (by positivity)))

end Shield

end
end MandelbrotArea.Periods.Surgery
