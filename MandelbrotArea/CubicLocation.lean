module

public import MandelbrotArea.CubicChange
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A direct center-location test from the parameter derivative

A large logarithmic derivative forces a nearby parameter where one
of two consecutive dynamical derivatives passes the polynomial test.
This bounds the period and the distance to the resulting center.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

@[expose] public def logPrice (c : ℂ) (n : ℕ) :=
  Real.log (2*((n:ℝ)+1)^3 * ‖dyn c n‖)

public lemma no_short_of_out (s : c ∉ attracting) (n : ℕ) : NoShort c n :=
  fun _ _ t ↦ s (mem_iUnion.mpr ⟨_,t⟩)

public lemma price_positive (s : c ∉ attracting) (n : ℕ) : 0 < logPrice c n :=
  Real.log_pos (by linarith only [cubic (no_short_of_out s n)])

public lemma no_deep (s : c ∉ attracting) (p : 0 < R)
    (h : ∀ x ∈ ball c R, ¬DeepPoint x n) :
    R * ‖deriv (fun z ↦ dyn z n) c‖ ≤ 2 * logPrice c n * ‖dyn c n‖ :=
  logarithmic_change (f:=fun z ↦ dyn z n) p
    (show 0 < 2*((n:ℝ)+1)^3 by positivity) (fun z _ ↦ dyn_analytic z n)
    (fun z m ↦ le_of_not_gt (h z m)) (by linarith only [cubic (no_short_of_out s n)])

public lemma next_change (c : ℂ) (n : ℕ) :
    deriv (fun z ↦ dyn z (n+1)) c =
      2*(deriv (critical n) c * dyn c n + critical n c * deriv (fun z ↦ dyn z n) c) := by
  simp only [dyn_succ,mul_assoc]
  exact ((((critical_entire n c).hasDerivAt).fun_mul
    (dyn_analytic c n).differentiableAt.hasDerivAt).const_mul 2).deriv

public lemma no_either (s : c ∉ attracting) (p : 0 < R)
    (h : ∀ x ∈ ball c R, ¬DeepPoint x n)
    (v : ∀ x ∈ ball c R, ¬DeepPoint x (n+1)) :
    R * ‖deriv (critical n) c‖ ≤ 2*(logPrice c n+logPrice c (n+1))*‖critical n c‖ := by
  have a := no_deep s p h
  have d := no_deep s p v
  rw [next_change,dyn_succ,norm_mul,norm_mul,norm_mul,Complex.norm_two] at d
  have w := norm_sub_norm_le (deriv (critical n) c * dyn c n)
    (-(critical n c * deriv (fun z ↦ dyn z n) c))
  rw [norm_neg,sub_neg_eq_add,norm_mul,norm_mul] at w
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s n).nonzero)
  linarith only [d,mul_le_mul_of_nonneg_left a (norm_nonneg (critical n c)),
    mul_le_mul_of_nonneg_left w p.le]

public theorem deep_near (s : c ∉ attracting) (p : 0 < R)
    (e : 2*(logPrice c n+logPrice c (n+1))*‖critical n c‖ < R * ‖deriv (critical n) c‖) :
    ∃ x ∈ ball c R, DeepPoint x n ∨ DeepPoint x (n+1) := by
  by_contra! h
  exact e.not_ge (no_either s p (fun x m ↦ (h x m).1) (fun x m ↦ (h x m).2))

public theorem locate (s : c ∉ attracting) (p : 0 < R)
    (e : 2*(logPrice c n+logPrice c (n+1))*‖critical n c‖ < R * ‖deriv (critical n) c‖) :
    ∃ H : ↑components, period H ≤ n+1 ∧
      dist c (central H).val < 16*(((n+1)/period H:ℕ):ℝ)^2 * R ∧
      ∃ x ∈ H.val, dist c x < R ∧ (dist x (central H).val)^2 * π ≤
        volume.real H.val * Real.log (2*(((n+1)/period H:ℕ):ℝ)) := by
  obtain ⟨x,hx,d⟩ := deep_near s p e
  obtain ⟨j,l,h⟩ : ∃ j ≤ n+1, DeepPoint x j :=
    d.elim (fun t ↦ ⟨n,by omega,t⟩) (fun t ↦ ⟨_,le_rfl,t⟩)
  obtain ⟨H,u,w,b,y⟩ := h.locate s
  have a := period_pos H
  have q : (1:ℕ) ≤ j / period H := (Nat.le_div_iff_mul_le a).mpr (by simpa)
  have r : 0 < ((j / period H:ℕ):ℝ) := by exact_mod_cast q
  have t : ((j/period H:ℕ):ℝ) ≤ (((n+1)/period H:ℕ):ℝ) :=
    by exact_mod_cast Nat.div_le_div_right l
  have v : dist c x < R := by rwa [dist_comm,← mem_ball]
  refine ⟨H,w.trans l,y.trans_lt ?_,x,u,v,b.trans ?_⟩
  · exact (mul_lt_mul_of_pos_left v (by positivity)).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ r.le t _) (by norm_num)) p.le)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left t (by norm_num))) measureReal_nonneg

end
end MandelbrotArea.Periods.Renorm.Visits
