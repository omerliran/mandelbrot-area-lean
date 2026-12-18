module

public import MandelbrotArea.SurgeryResidualProductLeg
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
# An earlier-root corridor for the complementary iterate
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

public theorem image (l : AnalyticOnNhd ℂ f univ) (p : 0 < ι) (v : 0 < d)
    (u : 0 < C) (q : 0 < γ)
    (b : ∀ z, Crossing S (γ*d) c z → Leg f c z E C ι d)
    (h : ∀ ε : ℝ, 0 < ε → Crossing S (ε*d) c x)
    (w : 0 < δ) :
    Crossing (Tube (f c) E C (ι/(4*C)) (d*‖deriv f c‖))
      (δ*(d*‖deriv f c‖)) (f c) (f x) := by
  let ε := min γ (min (ι/16) (δ/(2*C)))
  have t : 0 < ε := lt_min q (lt_min (by positivity) (by positivity))
  have g : ε ≤ γ := min_le_left _ _
  have a : 8*ε < ι := by
    have e : ε ≤ ι/16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [e,p]
  have r : ε*(2*C) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  intro P j k
  suffices H : Crossing S (γ*d) c x ∧ P (f x) from H.2
  refine h _ t (fun y ↦ Crossing S (γ*d) c y ∧ P (f y)) ⟨fun _ e _ ↦ e,j⟩ ?_
  rintro z m y n Y ⟨Z,X⟩
  have W : Crossing S (γ*d) c y := fun Q x e ↦
    e _ m _ n (Y.trans (mul_le_mul_of_nonneg_right g v.le)) (Z Q x e)
  refine ⟨W,k _ ((b z Z).tube l p v u) _ ((b y W).tube l p v u) ?_ X⟩
  apply (b z Z).step l
  · rw [dist_comm]
    linarith only [Y,mul_lt_mul_of_pos_right a v]
  rw [dist_comm]
  linarith only [mul_le_mul_of_nonneg_right Y u.le,mul_le_mul_of_nonneg_right r v.le]

public theorem Leg.combine (l : AnalyticOnNhd ℂ f univ) (p : 0 < ι) (v : 0 < d)
    (u : 0 < C) (h : Leg f c x E C ι d) (a : 0 < ‖deriv f c‖)
    (e : InjOn g (ball (f x) (α*(d*‖deriv f c‖)))) :
    InjOn (g ∘ f) (ball x ((min (ι/16) (α/(2*C)))*d)) := by
  have b (z) (m : z ∈ ball x ((min (ι/16) (α/(2*C)))*d)) : 8*dist z x < ι*d := by
    have t := (mem_ball.mp m).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) v.le)
    linarith only [t,mul_pos p v]
  have w (z) (m : z ∈ ball x ((min (ι/16) (α/(2*C)))*d)) :
      f z ∈ ball (f x) (α*(d*‖deriv f c‖)) := by
    rw [mem_ball]
    apply lt_of_le_of_lt (physical_growth (l.mono (subset_univ _)) h.injective (b _ m)).1
    have t := (mem_ball.mp m).trans_le (mul_le_mul_of_nonneg_right
      (min_le_right _ _) v.le)
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at t
    linarith only [mul_le_mul_of_nonneg_left h.upper (by positivity : 0 ≤ 2*dist z x),
      mul_lt_mul_of_pos_right t a]
  have q (z) (m : z ∈ ball x ((min (ι/16) (α/(2*C)))*d)) : z ∈ ball x (ι*d) :=
    mem_ball.mpr (by linarith only [b _ m,dist_nonneg (x:=z) (y:=x)])
  exact fun _ m _ n j ↦ h.injective (q _ m) (q _ n) (e (w _ m) (w _ n) j)

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
