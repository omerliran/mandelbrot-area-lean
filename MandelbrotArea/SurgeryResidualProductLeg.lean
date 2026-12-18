module

public import MandelbrotArea.SurgeryResidualProductChain
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Transporting the tube radius by Koebe's quarter theorem
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}

public structure Leg (f : ℂ → ℂ) (c x : ℂ) (E : Set ℂ) (C ι d : ℝ) : Prop where
  span : dist (f x) (f c) ≤ C*d*‖deriv f c‖
  upper : ‖deriv f x‖ ≤ C*‖deriv f c‖
  lower : ‖deriv f c‖ ≤ C*‖deriv f x‖
  injective : InjOn f (ball x (ι*d))
  omits : ∀ z ∈ ball x (ι*d), f z ∉ E

namespace Leg

public theorem tube (l : AnalyticOnNhd ℂ f univ) (p : 0 < ι) (v : 0 < d)
    (u : 0 < C) (h : Leg f c x E C ι d) :
    f x ∈ Tube (f c) E C (ι/(4*C)) (d*‖deriv f c‖) := by
  refine ⟨by rw [← mul_assoc];exact h.span,?_⟩
  intro z a
  by_contra! b
  have w : dist z (f x) < ι*d*‖deriv f x‖/4 := by
    rw [dist_comm,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at b
    apply lt_of_mul_lt_mul_right _ u.le
    linarith only [b,mul_le_mul_of_nonneg_left h.lower (mul_pos p v).le]
  obtain ⟨y,t,rfl⟩ := koebe_quarter' (l.mono (subset_univ _)) h.injective (mem_ball.mpr w)
  exact h.omits _ t a

public lemma step (l : AnalyticOnNhd ℂ f univ) (h : Leg f c x E C ι d)
    (j : 8*dist y x < ι*d) (v : 2*dist y x*C ≤ δ*d) :
    dist (f x) (f y) ≤ δ*(d*‖deriv f c‖) := by
  rw [dist_comm]
  apply (physical_growth (l.mono (subset_univ _)) h.injective j).1.trans
  linarith only [mul_le_mul_of_nonneg_left h.upper (by positivity : 0 ≤ 2*dist y x),
    mul_le_mul_of_nonneg_right v (norm_nonneg (deriv f c))]

end Leg

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
