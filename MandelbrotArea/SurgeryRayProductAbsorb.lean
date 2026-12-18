module

public import MandelbrotArea.SurgeryRayProductScale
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
# Eliminating all dependence on the unknown center scale from the count
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


public lemma absorb (p : 0 < d) (q : 0 < t) (j : 1 ≤ A) :
    2*10^17*Real.log (d/t)*A*t ≤
      2*10^17*Real.log (10^18*A)*A*t + d/5 := by
  have a := one_pos.trans_le j
  have k : 0 < 10^18*A := by positivity
  have y := Real.log_le_sub_one_of_pos (div_pos (div_pos p q) k)
  rw [Real.log_div (by positivity) k.ne'] at y
  have v := mul_le_mul_of_nonneg_right y (show 0 ≤ A*t by positivity)
  rw [sub_mul _ 1,show d/t/(10^18*A)*(A*t) = d/10^18 by field_simp] at v
  linarith only [v,mul_pos a q]

public lemma base_pos (m : ℕ) : 0 ≤ base m :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (by norm_num))

namespace Segment
variable {I J : Finset (↑components)} (u : Segment c H x d t)
include u

public theorem explicit_bound (a : 1 ≤ L)
    (h : total c (4*period H) d (Double.nearby c (4*period H) 4 (L*d)) ≤ A) :
    L*d ≤ 4*10^17 * (base (4*period H) + (L + Real.log (10^18*A))*A) * t := by
  have j := (u.mass (le_mul_of_one_le_left u.positive.le a)).trans h
  have y := zero_le_one.trans j
  have p := u.positive
  have q := u.pos
  have w := Real.log_nonneg ((one_le_div q).mpr u.small)
  have z := base_pos (4*period H)
  have b : 0 ≤ 2*Real.log (d/t)*A := by positivity
  have f := u.scale a h (B:=base (4*period H)+L*A+2*Real.log (d/t)*A)
    (by linarith only [z,b,one_le_mul_of_one_le_of_one_le a j])
    (by linarith only [z,b]) (by linarith only [one_le_mul_of_one_le_of_one_le a j])
  have r := absorb p q j
  have c₁ : d ≤ L*d := le_mul_of_one_le_left p.le a
  have e : L*d ≤ 10^17*base (4*period H)*t + 10^17*L*A*t +
      2*10^17*Real.log (10^18*A)*A*t + d/5 := by linarith only [f,r]
  have e₀ : 0 ≤ base (4*period H)*t := mul_nonneg z q.le
  have e₁ : 0 ≤ L*A*t := mul_nonneg (mul_nonneg (zero_le_one.trans a) y) q.le
  linear_combination 2*e + c₁ + (3/5)*p + (2*10^17)*e₀ + (2*10^17)*e₁

end Segment

end RayProduct

end
end MandelbrotArea.Periods.Surgery
