module

public import MandelbrotArea.SurgeryRayProductAbsorb
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A local estimate at every sufficiently old nearest center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


@[expose] public def neighborhood (c : ℂ) (H : ↑components) (L : ℝ) :=
  Double.nearby c (4*period H) 4 (L * dist c (central H).val)

@[expose] public def weight (c : ℂ) (H : ↑components) (L : ℝ) :=
  total c (4*period H) (dist c (central H).val) (neighborhood c H L)

public theorem local_estimate (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) (a : 1 ≤ L) (j : weight c H L ≤ A) :
    L * (dist c (central H).val * jac H) ≤
      4*10^29 * (base (4*period H) + (L + Real.log (10^18*A))*A) := by
  obtain ⟨x,u⟩ := segment_at s h k
  have p := u.explicit_bound a j
  have z := zero_le_one.trans a
  let B := base (4*period H)+(L+Real.log (10^18*A))*A
  have q : 0 ≤ B := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left ((mul_nonneg z u.positive.le).trans p)
      u.pos) (by norm_num : 0 < (4:ℝ)*10^17)
  have v : offset H * jac H ≤ 10^12 := by
    rw [offset]
    linarith only [(Edge.scales H).2]
  change L*(dist c (central H).val * jac H) ≤ 4*10^29*B
  change L*dist c (central H).val ≤ 4*10^17*B*offset H at p
  linarith only [mul_le_mul_of_nonneg_right p (jac_pos H).le,mul_le_mul_of_nonneg_left v q]

public lemma threshold (p : 1 ≤ B) (a : 1 ≤ L) (j : 1 ≤ r) (l : Real.log r ≤ L)
    (h : b ≤ L*r) :
    b + (L + Real.log (10^18*(B*r)))*(B*r) ≤
      (2 + Real.log (10^18*B))*L*(B*r) + L*r := by
  have u := one_pos.trans_le p
  have v := one_pos.trans_le j
  have w := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 10^18) p)
  rw [← mul_assoc ((10:ℝ)^18),Real.log_mul (by positivity) v.ne']
  refine add_le_add h (mul_le_mul_of_nonneg_right ?_ (mul_nonneg u.le v.le)) |>.trans_eq
    (add_comm _ _)
  linarith only [l,le_mul_of_one_le_right w a]

@[expose] public def constant (B : ℝ) := 4*10^29 * ((2 + Real.log (10^18*B))*B+1)

public lemma constant_pos (p : 1 ≤ B) : 0 < constant B := by
  have a := one_pos.trans_le p
  have w := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 10^18) p)
  unfold constant
  positivity

public theorem contact (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) (p : 1 ≤ B)
    (a : 1 ≤ L) (l : Real.log (times n H) ≤ L)
    (b : base (4*period H) ≤ L * times n H) (j : weight c H L ≤ B * times n H) :
    dist c (central H).val * jac H ≤ constant B * times n H := by
  have y := local_estimate s h k a j
  have v := threshold p a (times_one h.1) l b
  apply le_of_mul_le_mul_left _ (one_pos.trans_le a)
  unfold constant
  linarith only [y,v]

end RayProduct

end
end MandelbrotArea.Periods.Surgery
