module

public import MandelbrotArea.CarvedSum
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
# Trading conformal radius against area on both sides of the pullback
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

@[expose] public def limit (C : ℝ) := 1048576*(C+1048576)

@[expose] public def Balance (R C B : ℝ) (f : ℂ → ℂ) :=
  (C+1048576)*(1024*R-‖deriv f 0‖) + R*Univalent.Cut.area f R ≤ R*(1048576+B)

public lemma Balance.initial (h : Chart c R i f g) (p : 0 < R)
    (e : ‖deriv f 0‖ = 1024*R) : Balance R C 0 f := by
  rw [Balance,e,sub_self,mul_zero,zero_add,add_zero]
  exact mul_le_mul_of_nonneg_left (area_bound p h.bound) p.le

public lemma Balance.lower (b : Balance R C B f) (d : Budget C) (p : 0 < R)
    (a : Account c R τ i B) : 256*R ≤ ‖deriv f 0‖ := by
  have f₀ := d.1
  have t := mul_nonneg p.le (area_nn f R)
  have w := mul_le_mul_of_nonneg_left (d.2 a) p.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < C+1048576)
  unfold Balance at b
  linarith only [b,t,w,p,mul_pos p f₀]

public lemma Chart.product (h : Chart c R i f g) (p : 0 < R) (m : v ∈ disk)
    (e : g v = c) :
    τ*R*‖dyn c i‖ * (1-‖v‖)^2 = 1024 * weight g v R τ * (Univalent.Cut.radius f v / R) := by
  have u := norm_pos_iff.mpr (h.source.inj.deriv_ne_zero isOpen_ball m (h.source.ana _ m))
  rw [weight,Univalent.Cut.radius,← h.critical_slope m e]
  field_simp
  ring

public lemma Balance.next (b : Balance R C B f) (d : Budget C)
    (h : Chart c R i f g) (p : 0 < R) (m : v ∈ disk) (e : g v = c) (u : Trim v φ)
    (a : limit C ≤ τ*R*‖dyn c i‖) :
    Balance R C (B + weight g v R τ ^ 2) (f ∘ φ) := by
  have f₀ := d.1
  have y := mul_le_mul_of_nonneg_left (u.area_loss h.target (mem_ball_zero_iff.mp m) p
    h.bound) p.le
  have z := mul_le_mul_of_nonneg_left (u.deriv_loss h.target h.bound h.base)
    (by positivity : 0 ≤ C+1048576)
  have t := mul_le_mul_of_nonneg_right a (sq_nonneg (1-‖v‖))
  rw [limit,h.product p m e] at t
  have l := mul_nonneg p.le (sq_nonneg (weight g v R τ - Univalent.Cut.radius f v / R))
  unfold Balance at b ⊢
  linarith only [b,y,z,mul_le_mul_of_nonneg_left t p.le,l]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
