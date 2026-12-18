module

public import MandelbrotArea.WeightedCuts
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
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transfer of the strict packing exponent to the derivative estimate
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

public lemma Balance.reserve (b : Balance R C B f) (d : Saving α C) (p : 0 < R)
    (a : Bill c R τ α i B) : 256*R ≤ ‖deriv f 0‖ := by
  have f₀ := d.pos
  have t := mul_nonneg p.le (area_nn f R)
  have w := mul_le_mul_of_nonneg_left (d.bound a) p.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < C+1048576)
  unfold Balance at b
  linarith only [b,t,w,p,mul_pos p f₀]

@[expose] public def Costly (c : ℂ) (g : ℂ → ℂ) (v : ℂ) (i : ℕ) (R τ σ α C : ℝ) :=
  limit C * (massUnit g v R τ σ) ^ (1-α/2) ≤ (σ/2)*(τ*R*‖dyn c i‖)

public lemma Visit.exchange (h : Visit c R τ i f g v) (p : 0 < R)
    (q : 0 < τ) (a : Short σ τ) (t : Costly c g v i R τ σ α C) :
    limit C * (1-‖v‖)^2 ≤ 1024 * (massUnit g v R τ σ)^(α/2) *
      (Univalent.Cut.radius f v / R) := by
  let w := massUnit g v R τ σ
  have d : 0 < w := mul_pos (half_pos a.1) (h.wt p q)
  have z : w^(1-α/2)*w^(α/2) = w := by
    rw [← Real.rpow_add d,sub_add_cancel,Real.rpow_one]
  have e := mul_le_mul_of_nonneg_right t (sq_nonneg (1-‖v‖))
  rw [mul_assoc (σ/2),h.chart.product p h.inside h.here] at e
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos d (1-α/2))
  change w ^ (1-α/2) * _ ≤ w ^ (1-α/2) * (1024 * w^(α/2) * _)
  rw [show w^(1-α/2)*(1024*w^(α/2)*(Univalent.Cut.radius f v/R)) =
    1024*(w^(1-α/2)*w^(α/2))*(Univalent.Cut.radius f v/R) by ring,z]
  unfold w massUnit
  unfold massUnit at e
  linarith only [e]

public lemma Balance.power_next (b : Balance R C B f) (d : Saving α C)
    (h : Visit c R τ i f g v) (p : 0 < R) (q : 0 < τ) (a : Short σ τ)
    (u : Trim v φ) (w : Costly c g v i R τ σ α C) :
    Balance R C (B + massUnit g v R τ σ ^ α) (f ∘ φ) := by
  have f₀ := d.pos
  have y := mul_le_mul_of_nonneg_left (u.area_loss h.chart.target h.rim p h.chart.bound) p.le
  have z := mul_le_mul_of_nonneg_left
    (u.deriv_loss h.chart.target h.chart.bound h.chart.base)
    (by positivity : 0 ≤ C+1048576)
  have t := h.exchange p q a w
  rw [limit] at t
  have l := mul_nonneg p.le (sq_nonneg (massUnit g v R τ σ ^ (α/2) -
    Univalent.Cut.radius f v / R))
  have m : 0 < massUnit g v R τ σ := mul_pos (half_pos a.1) (h.wt p q)
  rw [sub_sq,← Real.rpow_mul_natCast m.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero] at l
  unfold Balance at b ⊢
  linarith only [b,y,z,mul_le_mul_of_nonneg_left t p.le,l]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
