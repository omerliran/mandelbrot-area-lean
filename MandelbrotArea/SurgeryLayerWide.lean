module

public import MandelbrotArea.SurgeryLayerContact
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
# A width supported by the total multiplicity in a larger disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


@[expose] public def size (c : ℂ) (n : ℕ) (R : ℝ) :=
  mass n (Double.nearby c n 4 R)

public structure Wide (c : ℂ) (C : ℝ) (n : ℕ) (r R : ℝ) : Prop where
  pos : 0 < r
  free : ∀ G : ↑components, period G ≤ n → r ≤ dist c (central G).val
  large : 10^36*r ≤ R
  nonempty : 1 ≤ size c n R
  scale : 10^18*r * Real.log (((n:ℝ)+1)^3*C) ≤ R*size c n R

public lemma mass_nonneg (n : ℕ) (J : Finset (↑components)) : 0 ≤ mass n J :=
  Finset.sum_nonneg fun G _ ↦ times_nonneg n G

public lemma mass_le (n : ℕ) (w : I ⊆ J) : mass n I ≤ mass n J :=
  Finset.sum_le_sum_of_subset_of_nonneg w (fun G _ _ ↦ times_nonneg n G)

namespace Wide

variable (u : Wide c C n r R)
include u

public lemma radius : 0 < R :=
  (mul_pos (by norm_num) u.pos).trans_le u.large

public lemma total :
    10^18*r * Crowd.total c n R (Double.nearby c n 4 R) ≤ 2 * (R*size c n R) := by
  have p := u.pos
  have q := u.radius
  unfold Crowd.total size mass
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G h
  have a := u.free G (Circuit.mem_near.mp h).1
  have b := p.trans_le a
  have k : R/dist c (central G).val ≤ (R/(10^18*r))^2 := by
    apply (div_le_div_of_nonneg_left q.le p a).trans
    rw [div_pow,div_le_div_iff₀ p (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left u.large (mul_pos p q).le]
  have z := log_sq (by positivity) (by positivity) k
  rw [Crowd.charge,mul_left_comm _ (times n G)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 10^18*r)) (times_nonneg n G)).trans_eq
  field_simp

public lemma bound : 10^18*r * cost c C n R ≤ 2*(R*size c n R) := by
  have p := u.pos
  have q := u.radius
  have h := le_mul_of_one_le_right q.le u.nonempty
  rw [cost,mul_max_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (max_le (by linarith only [u.large,p,h]) (by linarith only [u.scale,q,h])) u.total

end Wide

end Layer

end
end MandelbrotArea.Periods.Surgery
