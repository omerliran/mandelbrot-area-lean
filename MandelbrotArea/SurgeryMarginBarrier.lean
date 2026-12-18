module

public import MandelbrotArea.SurgeryMarginTransfer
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
# An unconditional linear loss in the distance to the omitted-center circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public theorem barrier (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c x < d) (v : x ∈ H.val) :
    n*(d-dist c x)*Tangent.depth H x ≤ 10^21*d*period H := by
  have p := dist_nonneg.trans_lt l
  have q := sub_pos.mpr l
  have r := positive s v
  have k : 10^18*d*period H ≤ 10^21*d*period H := by
    linarith only [mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (period H))]
  by_cases y : radius H x ≤ (d-dist c x)-(d-dist c x)^2/(128*d)
  · exact (contact s h q (by ring) r y).le.trans k
  obtain ⟨a,z,u,w,e⟩ := direction s v d
  have b : d-dist c x ≤ d := sub_le_self _ dist_nonneg
  obtain ⟨t,g,j,f⟩ := cross s q b u w (by rwa [e,lt_iff_not_ge])
  have a₀ := g.positive g.order le_rfl
  have R : dist c (ray a z t) = d-t := by
    simpa only [w] using distance a u j
  have T := contact s h g.end_pos R a₀ f.le
  have J := g.transfer
  rw [e] at J
  linarith only [T,mul_le_mul_of_nonneg_left J (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (period H))]

public theorem depth (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c x < d) (v : x ∈ H.val) :
    times n H*(d-dist c x)*Tangent.depth H x ≤ 10^21*d := by
  have r := Tangent.depth_pos v
  apply le_of_mul_le_mul_right _ (show 0 < (period H:ℝ) by exact_mod_cast period_pos H)
  linarith only [barrier s h l v,mul_le_mul_of_nonneg_right (Approach.period_upper n H)
    (mul_nonneg (sub_nonneg.mpr l.le) r.le)]

public theorem multiplier (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c (Dirichlet.g H z) < d) (v : ‖z‖ < 1) :
    times n H*(d-dist c (Dirichlet.g H z))*(1-‖z‖) ≤ 10^21*d := by
  have y : Dirichlet.g H z ∈ H.val := by
    rw [← Dirichlet.image]
    exact ⟨z,mem_ball_zero_iff.mpr v,rfl⟩
  have t := depth s h l y
  rw [Tangent.depth,Tangent.mark,(Approach.univalent H).inj.leftInvOn_invFunOn
    (mem_ball_zero_iff.mpr v)] at t
  exact t

end Margin

end
end MandelbrotArea.Periods.Surgery
