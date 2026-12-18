module

public import MandelbrotArea.SurgeryEnergyBand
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
# Coordinates on any disk containing the chosen centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


@[expose] public def coordinate (c : ℂ) (D : ℝ) (H : ↑components) :=
  ((central H).val-c) / (D:ℂ)

@[expose] public def bias (c : ℂ) (D α : ℝ) (G : ↑components) :=
  Real.log (D / dist c (central G).val) - Real.log α / 2

public lemma unit (p : 0 < D) (t : dist c (central H).val ≤ D) :
    ‖coordinate c D H‖ ≤ 1 := by
  rw [coordinate,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,← dist_eq_norm,
    dist_comm,div_le_one p]
  exact t

public lemma bias_nonneg (s : c ∉ attracting) (p : 0 < α) (q : α < 1)
    (t : dist c (central H).val ≤ D) : 0 ≤ bias c D α H := by
  exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos p.le q.le)
    (by norm_num)).trans (Real.log_nonneg ((one_le_div (center_dist_pos s H)).mpr t)))

public lemma distance (p : 0 < D) (c : ℂ) (H G : ↑components) :
    ‖coordinate c D H-coordinate c D G‖ =
      dist (central H).val (central G).val / D := by
  rw [coordinate,coordinate,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p,← dist_eq_norm]

public lemma compare (s : c ∉ attracting) (p : 0 < α) (q : α < 1)
    (h : dist c (central H).val ≤ D) (t : dist c (central G).val ≤ D)
    (l : H ≠ G) (n : ℕ) :
    pairLog c n H G + times n G * kernel α (coordinate c D H) (coordinate c D G) ≤
      times n G * bias c D α G := by
  have b := center_dist_pos s G
  have a := b.trans_le t
  have d := dist_pos.mpr (Cluster.central_separate l)
  have e : coordinate c D H ≠ coordinate c D G := by
    apply sub_ne_zero.mp
    apply norm_pos_iff.mp
    rw [distance a]
    exact div_pos d a
  have k := pair p q (unit a h) (unit a t) e
  rw [distance a,Real.log_div d.ne' a.ne'] at k
  rw [pairLog,← mul_add,bias,Real.log_div d.ne' b.ne',Real.log_div a.ne' b.ne']
  exact mul_le_mul_of_nonneg_left (by linarith only [k]) (times_nonneg _ _)

end Energy

end
end MandelbrotArea.Periods.Surgery
