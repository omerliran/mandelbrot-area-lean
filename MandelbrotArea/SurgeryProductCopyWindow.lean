module

public import MandelbrotArea.SurgeryProductCopyScan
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
# A long second index gives wide univalence at the shorter one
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

public lemma compare (s : c ∉ attracting) (y : Best c n i j L) (o : 0 < L)
    (u : k ≤ i) (p : 0 < B) (v : 2*B*T^2 ≤ L)
    (a : ‖critical m c‖ ≤ T*‖critical j c‖)
    (h : dist (critical k c) (critical i c) ≤ B*OptimalProduct.amount c i m) :
    ‖dyn c i‖ ≤ 2*‖dyn c k‖ := by
  have t := y k j (by omega)
  have q := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s j))
  unfold OptimalProduct.score OptimalProduct.amount at t
  unfold OptimalProduct.amount at h
  apply le_of_mul_le_mul_left _ (mul_pos o q)
  linarith only [t,h,dist_triangle (critical k c) (critical i c) (critical n c),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (mul_nonneg p.le (norm_nonneg (dyn c i))),
    mul_le_mul_of_nonneg_right v (mul_nonneg q.le (norm_nonneg (dyn c i)))]

public theorem window (s : c ∉ attracting) (y : Best c n i j L) (o : 0 < L)
    (p : 0 < B) (v : 100000*B*T^2 ≤ L)
    (a : ‖critical m c‖ ≤ T*‖critical j c‖)
    (u : ∀ k ≤ i, 100000*B*‖critical m c‖^2 ≤ ‖critical k c‖^2) :
    InjOn ((quad c)^[i]) (ball c (B*‖critical m c‖^2)) := by
  apply HalfProduct.Wide.inj s p
  intro k l r e
  have w := compare s y o (by omega : k ≤ i) (show 0 < 50000*B by positivity)
    (by linarith only [v] : 2*(50000*B)*T^2 ≤ L) a e
  linarith only [mul_le_mul_of_nonneg_right (u l (by omega)) (norm_nonneg (dyn c k)),
    mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ B*‖critical m c‖^2)]

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
