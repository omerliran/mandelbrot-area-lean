module

public import MandelbrotArea.SurgerySingleDeepAlternative
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A derivative estimate with no dependence on the depth of the late return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


@[expose] public def fraction (η : ℝ) := (η*(η^2/10^6))^2

public lemma fraction_pos (u : 0 < η) : 0 < fraction η := by
  unfold fraction
  positivity

public lemma fraction_le (u : 0 < η) (v : η ≤ 1) : fraction η ≤ 1 := by
  apply pow_le_one₀ (by positivity)
  apply (mul_le_of_le_one_left (by positivity : 0 ≤ η^2/10^6) v).trans
  linarith only [pow_le_one₀ u.le v (n:=2)]

public theorem Half.small (a₀ : Half c m r) (s : c ∉ attracting) (o : 0 < r)
    (a : 0 < A) (w : Low c A (p+m))
    (l : r^2 ≤ dist (critical p c) c) (v : 0 < η) (t : η ≤ 1)
    (b : ∀ y, Earlier c m y → η * dist (critical p c) c ≤ dist (critical p c) y) :
    fraction η * r^2 * ‖dyn c p‖ ≤ 33554432*A*dist (critical p c) c := by
  let R := η^2/10^6*r
  have d : 0 < R := by unfold R; positivity
  have q : 10^6*R = η^2*r := by unfold R;ring
  have x : 0 < dist (critical p c) c := (sq_pos_of_pos o).trans_le l
  have y (j) (k : j < m) (n : ‖critical j c‖ ≤ r) :
      10^4*R ≤ dist (critical p c) c * ‖dyn c j‖ := by
    have h := (a₀.simple s o k n).floor
    have u := mul_le_mul_of_nonneg_right
      (show ‖critical j c‖*r ≤ dist (critical p c) c by
        linarith only [l,mul_le_mul_of_nonneg_right n o.le]) (norm_nonneg (dyn c j))
    linarith only [q,h,u,mul_le_mul_of_nonneg_right h o.le,d,
      mul_le_of_le_one_left o.le (pow_le_one₀ v.le t (n:=2))]
  have Y := (a₀.control s o a w d x v t b q.le y).slope
  have Z := (mul_le_of_le_one_left (sq_nonneg r) (fraction_le v t)).trans l
  rw [show (η*R)^2 = fraction η * r^2 by unfold R fraction;ring,min_eq_left Z] at Y
  exact Y

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
