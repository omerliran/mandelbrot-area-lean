module

public import MandelbrotArea.SurgeryResidualProductTiming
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
# Quantitative transport of one mesh size through an iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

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
open ResidualProduct

public theorem carry (l : AnalyticOnNhd ℂ f univ) (p : 0 < ι) (v : 0 < d)
    (u : 0 < C) (_q : 0 < γ)
    (b : ∀ z, Crossing S (γ*d) c z → Leg f c z E C ι d)
    (_w : 0 < δ) (h : Crossing S ((min γ (min (ι/16) (δ/(2*C))))*d) c x) :
    Crossing (Tube (f c) E C (ι/(4*C)) (d*‖deriv f c‖))
      (δ*(d*‖deriv f c‖)) (f c) (f x) := by
  let ε := min γ (min (ι/16) (δ/(2*C)))
  have g : ε ≤ γ := min_le_left _ _
  have a : 8*ε < ι := by
    have e : ε ≤ ι/16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [e,p]
  have r : ε*(2*C) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  intro P j k
  suffices H : Crossing S (γ*d) c x ∧ P (f x) from H.2
  refine h (fun y ↦ Crossing S (γ*d) c y ∧ P (f y)) ⟨fun _ e _ ↦ e,j⟩ ?_
  rintro z m y n Y ⟨Z,X⟩
  have W : Crossing S (γ*d) c y := fun Q x e ↦
    e _ m _ n (Y.trans (mul_le_mul_of_nonneg_right g v.le)) (Z Q x e)
  refine ⟨W,k _ ((b z Z).tube l p v u) _ ((b y W).tube l p v u) ?_ X⟩
  apply (b z Z).step l
  · rw [dist_comm]
    linarith only [Y,mul_lt_mul_of_pos_right a v]
  rw [dist_comm]
  linarith only [mul_le_mul_of_nonneg_right Y u.le,mul_le_mul_of_nonneg_right r v.le]

end ProductPath

end
end MandelbrotArea.Periods.Surgery
