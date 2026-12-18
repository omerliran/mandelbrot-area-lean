module

public import MandelbrotArea.SurgeryParabolaProfile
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
# Telescope the depth through the preceding disk chain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}


namespace Profile

variable (P₀ : Profile H z t)
include P₀

public lemma positive (p : 0 < u) (b : u ≤ 1) : 0 < level H z t u := by
  have r := P₀.pos
  have l := pow_le_of_le_one p.le b (by norm_num : 2 ≠ (0:ℕ))
  have w : t*u^3 ≤ t*u^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le b
    (by norm_num : 2 ≤ (3:ℕ))) r.le
  apply Tangent.depth_pos (P₀.retained u p b _)
  rw [mem_ball,dist_comm,Cone.distance H P₀.unit w]
  linarith only [mul_lt_mul_of_pos_left
    (show u^2/128 < u by linarith only [l,p]) (by positivity : 0 < t*u^2)]

public lemma half (p : 0 < u) (b : u ≤ 1) : value H z t (u/2) ≤ value H z t u := by
  have k := telescope p.le b (P₀.positive (half_pos p)
    (by linarith only [b])).le (P₀.shift p b)
  have r := P₀.pos
  unfold value
  linarith only [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ t*u^3)]

public lemma base (p : 0 < u) (l : Edge.radius H ≤ 16*(t*u^3))
    (k : t*u^3 ≤ Edge.radius H/2) : Edge.radius H ≤ 48*value H z t u := by
  have r := P₀.pos
  have a : ball (central H).val (Edge.radius H) ⊆ H.val := by
    rw [Edge.radius,exact_disk,central_spec]
    exact ball_infDist_compl_subset
  have d : 2*dist (along H z (t*u^3)) (central H).val ≤ Edge.radius H := by
    rw [← Cone.start H z,Cone.distance H P₀.unit (by positivity : 0 ≤ t*u^3)]
    linarith only [k]
  have w := (Tangent.half a (Edge.pos H) d).1
  rw [Tangent.center] at w
  have y := one_le_pow₀ (show 1 ≤ 1+4*u by linarith only [p]) (n:=2)
  rw [value,level]
  linarith only [l,mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ t*u^3),
    mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ t*u^3*(1+4*u)^2)]

end Profile

end Parabola

end
end MandelbrotArea.Periods.Surgery
