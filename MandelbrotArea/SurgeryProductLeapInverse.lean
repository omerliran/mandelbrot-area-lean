module

public import MandelbrotArea.SurgeryProductCopyAlternative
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
# Expansion at close returns gives an inverse past zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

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
open ProductCopy

public theorem inverse (s : c ∉ attracting) (b : 1 ≤ B)
    (u : ∀ k ≤ j, ‖critical j c‖ ≤ ‖critical k c‖)
    (h : ∀ k < j, ‖critical k c‖ ≤ 3*B*‖critical j c‖ →
      120000*B^2 ≤ ‖dyn c (k+1)‖) :
    Backward.Inverse c (critical j c) c j (B*‖critical j c‖) := by
  have w := one_pos.trans_le b
  have p := norm_pos_iff.mpr (LocalSize.no_zero s j)
  let r := B*‖critical j c‖
  have z : 0 < r := mul_pos w p
  apply LocalProduct.family (n:=j) (r:=20000*r) (T:=2*r) (y:=critical j c) _ le_rfl z
    (by linarith only [z]) (by rw [dist_self,zero_add])
  intro i k v t
  have a := dist_triangle (critical i c) (critical j c) 0
  rw [dist_zero_right,dist_zero_right] at a
  change dist (critical i c) (critical j c) ≤ 2*(B*‖critical j c‖) at t
  have x : ‖critical i c‖ ≤ 3*B*‖critical j c‖ :=
    by linarith only [a,t,le_mul_of_one_le_left p.le b]
  have l := h _ (by omega) x
  rw [critical_step] at l
  have V : 20000*B ≤ ‖critical j c‖*‖dyn c i‖ := by
    apply le_of_mul_le_mul_left _ w
    linarith only [l,mul_le_mul_of_nonneg_right x (norm_nonneg (dyn c i))]
  unfold r
  linarith only [mul_le_mul_of_nonneg_right V p.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (u k (by omega)) 2)
      (norm_nonneg (dyn c i))]

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
