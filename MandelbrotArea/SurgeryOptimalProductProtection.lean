module

public import MandelbrotArea.SurgeryOptimalProductSafe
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
# A shield for the second index or a smaller radius farther along
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OptimalProduct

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
open ProductPath

public lemma protect (s : c ∉ attracting) (h : Best c n i j L) (v : 1 ≤ L)
    (u : k ≤ i) (q : k ≤ j) (a : ‖dyn c (i+1)‖ ≤ 1)
    (t : ‖critical k c‖ ≤ T*‖critical j c‖) :
    Gap.Shielded c k (160000*T^2) := by
  have w := pow_le_pow_left₀ (norm_nonneg _) t 2
  rw [mul_pow] at w
  intro m l z e
  have g : ‖critical j c‖^2 ≤ 160000*dist z c := by
    by_cases r : i ≤ j
    · exact h.inclusive s v r a _ ⟨_,l.trans u,e⟩
    exact h.safe s v ((l.trans q).trans_lt (not_le.mp r)) e
  exact w.trans ((mul_le_mul_of_nonneg_left g (sq_nonneg T)).trans_eq (by ring))

public lemma replace (w : Short c n i j M H C) (l : k ≤ j) (a : 0 < A)
    (t : ‖critical k c‖ ≤ T*‖critical j c‖) (v : A*T^2 ≤ M) :
    Short c n i k A H C := by
  have g := w.early
  refine ⟨⟨by omega,w.witness.2.1,?_⟩,by omega,?_⟩
  · intro y e
    apply lt_of_le_of_lt _ (w.witness.2.2 y e)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) t 2)
      (by positivity : 0 ≤ A*‖dyn c i‖),mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ ‖critical j c‖^2*‖dyn c i‖)]
  intro m u d
  have := w.after _ u d
  omega

public lemma weak (s : c ∉ attracting) (h : Witness c n i j M C)
    (r : dist (critical i c) (critical n c) ≤ ‖critical n c‖)
    (b : ‖dyn c (n+1)‖ ≤ B) (v : 2*B*Span.scaleCost ≤ M) :
    ‖dyn c (i+1)‖ ≤ 1 := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have q := one_pos.trans_le Span.scale_one
  have t := dist_triangle (critical i c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at t
  have w := ResidualProduct.witness_ratio s h
  rw [critical_step] at b ⊢
  apply le_of_mul_le_mul_left _ (show 0 < ‖critical n c‖*‖dyn c n‖*Span.scaleCost by
    have := norm_pos_iff.mpr (no_short_of_out s n).nonzero
    positivity)
  linarith only [mul_lt_mul_of_pos_right w p,
    mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ ‖dyn c i‖*‖critical n c‖),
    mul_le_mul_of_nonneg_right b
      (by positivity : 0 ≤ 2*Span.scaleCost*‖dyn c i‖*‖critical n c‖),
    mul_le_mul_of_nonneg_right (by linarith only [t,r] : ‖critical i c‖ ≤ 2*‖critical n c‖)
      (by positivity : 0 ≤ ‖dyn c i‖*‖critical n c‖*‖dyn c n‖*Span.scaleCost)]

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
