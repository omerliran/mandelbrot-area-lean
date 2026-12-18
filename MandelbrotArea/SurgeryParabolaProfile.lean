module

public import MandelbrotArea.SurgeryParabolaFraction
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
# Retained disks ahead of successive points on a ray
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


public structure Profile (H : ↑components) (z : ℂ) (t : ℝ) : Prop where
  unit : ‖z‖ = 1
  pos : 0 < t
  large : Edge.radius H ≤ 2*t
  retained : ∀ u : ℝ, 0 < u → u ≤ 1 →
    ball (along H z (t*u^2)) ((t*u^2)*(1-u^2/128)) ⊆ H.val

@[expose] public def level (H : ↑components) (z : ℂ) (t u : ℝ) :=
  Tangent.depth H (along H z (t*u^3))

@[expose] public def value (H : ↑components) (z : ℂ) (t u : ℝ) :=
  t*u^3*(1+4*u)^2 * level H z t u

namespace Profile
variable (P₀ : Profile H z t)
include P₀

public lemma shift (p : 0 < u) (b : u ≤ 1) :
    (2-u-u^2/128)*(1/8-u/128) * level H z t (u/2) ≤
      (2-u/8-u^2/128)*(1-u/128) * level H z t u := by
  let w := t*u^2
  have r := P₀.pos
  have l : 0 < w := by unfold w; positivity
  have k := pow_le_of_le_one p.le b (by norm_num : 2 ≠ (0:ℕ))
  have a : 0 < w*(1-u^2/128) := mul_pos l (by linarith only [k,b])
  have f : 0 ≤ w*(1-u) := mul_nonneg l.le (sub_nonneg.mpr b)
  have y : w*(1-u) ≤ w*(1-u/8) := mul_le_mul_of_nonneg_left (by linarith only [p]) l.le
  have e : w*(1-u/8) < w*(1-u^2/128) :=
    mul_lt_mul_of_pos_left (by linarith only [k,p]) l
  have q := weighted P₀.unit (P₀.retained u p b) a f y e
  change (_ + _)*(_ - _)*Tangent.depth H (along H z (w-w*(1-u/8))) ≤
    (_ - _)*(_ + _)*Tangent.depth H (along H z (w-w*(1-u))) at q
  rw [show w-w*(1-u/8) = t*(u/2)^3 by unfold w; ring,
    show w-w*(1-u) = t*u^3 by unfold w; ring] at q
  unfold level
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos l) p)
  unfold w at *
  linarith only [q]

end Profile

end Parabola

end
end MandelbrotArea.Periods.Surgery
