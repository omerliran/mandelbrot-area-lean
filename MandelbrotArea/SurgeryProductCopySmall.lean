module

public import MandelbrotArea.SurgeryProductCopyReplica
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
# An expanding copy still costs an arbitrarily small fraction of the final derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductCopy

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
open OptimalProduct

public structure Small (c : ℂ) (n i m : ℕ) (A : ℝ) : Prop where
  location : ∀ y ∈ zeros c n,
    A*dist (critical (i+(m+1)) c) (critical i c) < dist y c*‖dyn c n‖
  slope : A*‖dyn c (i+(m+1))‖ < ‖dyn c n‖

public theorem small (s : c ∉ attracting) (a : 0 < A) (t : 1 ≤ T) (b : 1 ≤ B)
    (w : Witness c n i j M C) (q : m ≤ j) (r : ‖critical m c‖ ≤ T*‖critical j c‖)
    (y : Best c n i j L) (o : 1 ≤ L) (z : Replica c i m B)
    (v : 512*A*T^3 ≤ M) : Small c n i m A := by
  have f := one_pos.trans_le t
  have x := w.1
  obtain ⟨g,e,h⟩ := rate s (by omega) y o q t r
  have u := dist_pos.mpr (show g ≠ c by
    rintro rfl
    obtain ⟨m,_,d⟩ := e
    exact LocalSize.no_zero s m ((critical_eq _ _).trans d))
  obtain ⟨d,k⟩ := z.orbit s b
  have R := pow_le_pow_left₀ (norm_nonneg _) r 2
  rw [mul_pow] at R
  have P : 512*A*T*(‖critical m c‖^2*‖dyn c i‖) ≤ M*(‖critical j c‖^2*‖dyn c i‖) := by
    linarith only [mul_le_mul_of_nonneg_right R
      (show 0 ≤ 512*A*T*‖dyn c i‖ by positivity),mul_le_mul_of_nonneg_right v
      (show 0 ≤ ‖critical j c‖^2*‖dyn c i‖ by positivity)]
  constructor
  · intro y E
    linarith only [mul_le_mul_of_nonneg_left d a.le,P,w.2.2 y E,
      mul_le_mul_of_nonneg_right t (show 0 ≤ A*‖critical m c‖^2*‖dyn c i‖ by positivity),
      show 0 ≤ A*‖critical m c‖^2*‖dyn c i‖ by positivity]
  · apply lt_of_mul_lt_mul_left _ u.le
    linarith only [mul_le_mul_of_nonneg_left k (mul_pos u a).le,
      mul_le_mul_of_nonneg_right h (mul_nonneg a.le (norm_nonneg (dyn c i))),P,w.2.2 g e]

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
