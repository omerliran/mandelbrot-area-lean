module

public import MandelbrotArea.SurgeryHalfProductSquare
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
# A uniform image disk after a shortened critical visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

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

@[expose] public def size (T C K : ℝ) := (1+cost T K+384*C*K)^2

public lemma size_one (t : 1 ≤ T) (u : 1 ≤ C) (k : 1 ≤ K) :
    1 ≤ size T C K := by
  have g := one_pos.trans_le t
  have o := one_pos.trans_le u
  have r := one_pos.trans_le k
  apply one_le_pow₀
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ cost T K by unfold cost;positivity))
    (le_add_of_nonneg_right (by positivity))

public theorem landing (s : c ∉ attracting) (_k : 1 ≤ K) (v : 0 < d)
    (q : ι ≤ 1) (u : 1 ≤ C) (h : Leg ((quad c)^[m]) c x {z | Earlier c 1 z} C ι d)
    (a : ‖critical m c‖ ≤ cost T K*‖critical j c‖)
    (b : d*‖dyn c m‖ ≤ 128*K*‖critical j c‖) :
    MapsTo ((quad c)^[m+1]) (ball x (small ι C*d))
      (ball c (size T C K*‖critical j c‖^2)) := by
  intro y r
  have D := (mem_ball.mp r).trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) v.le)
  have F : 8*dist y x < ι*d := by linarith only [D,dist_nonneg (x:=y) (y:=x)]
  have E : dist y x ≤ d := by
    linarith only [F,mul_le_mul_of_nonneg_right q v.le,v]
  have H := (physical_growth ((iterate_entire c m).mono (subset_univ _)) h.injective F).1
  have U := mul_le_mul E h.upper (norm_nonneg _) v.le
  have P := dist_triangle ((quad c)^[m] y) ((quad c)^[m] x) 0
  rw [dist_zero_right,dist_zero_right] at P
  have Y := dist_triangle ((quad c)^[m] x) ((quad c)^[m] c) 0
  rw [dist_zero_right,dist_zero_right,← critical_eq m c] at Y
  have z : ‖deriv ((quad c)^[m]) c‖ = ‖dyn c m‖ := by rw [(state _ _ _).2.deriv];rfl
  have j' := h.span
  rw [z,← critical_eq] at j'
  rw [z] at U
  rw [mem_ball,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,size,← mul_pow]
  apply pow_lt_pow_left₀ _ (norm_nonneg _) (by decide)
  linarith only [U,H,P,Y,j',a,mul_le_mul_of_nonneg_left b (zero_le_one.trans u),
    norm_pos_iff.mpr (LocalSize.no_zero s j)]

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
