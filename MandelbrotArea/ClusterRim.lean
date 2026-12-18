module

public import MandelbrotArea.ClusterGrowth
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
# Components not included in the product

Only centers inside a period-dependent search radius need to be
included. The same bound works for every orbit segment up to time n.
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

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


@[expose] public def Contains (c : ℂ) (H : ↑components) (n : ℕ) (R : ℝ)
    (I : Finset (↑components)) :=
  ∀ G : ↑components, G ∉ I → period G ≤ n →
    16 * (((period H/period G+1:ℕ):ℝ))^2 * R ≤ dist c (central G).val

public lemma Contains.outside (l : Contains c H n R I) (s : c ∉ attracting)
    (p : period H ≤ n) (v : x ∈ ball c R) (t : G ∉ I)
    (b : ‖z‖ < 1) (e : Dirichlet.g G z = x) (j : i ≤ n) :
    1 ≤ 4^(n/period H) * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by
  have w := cubic_interior G b i
  rw [e] at w
  by_cases m : period G ≤ n
  · have a : 1/2 ≤ ‖z‖^(period H/period G+1) := by
      by_contra! h
      obtain ⟨u,y⟩ := depth h
      have k := (center_distance s G b).trans
        (mul_le_mul_of_nonneg_right (stretch_cost u y) dist_nonneg)
      rw [e] at k
      have d : dist c x < R := by rwa [dist_comm,← mem_ball]
      exact (l G t m).not_gt (k.trans_lt (mul_lt_mul_of_pos_left d (by positivity)))
    have y := pow_le_pow_of_le_one (norm_nonneg _) b.le
      ((Nat.div_le_div_right j).trans (div_span H G n p))
    rw [pow_mul] at y
    have k := (pow_le_pow_left₀ (by norm_num) a (2*(n/period H))).trans (y.trans w)
    rw [pow_mul,show ((1:ℝ)/2)^2 = 4⁻¹ by norm_num,inv_pow,← one_div,
      div_le_iff₀ (by positivity),mul_comm] at k
    exact k
  rw [Nat.div_eq_of_lt (j.trans_lt (not_le.mp m)),pow_zero] at w
  exact w.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

public lemma raw (l : Contains c H n (L*r) I) (o : Outer c r I) (u : H ∈ I)
    (s : c ∉ attracting) (p : period H ≤ n) (a : 1 ≤ L) (v : x ∈ ball c (L*r))
    (j : i ≤ n) :
    ‖block c i I x‖ ≤ (16*L)^mass n I * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by
  have b := zero_le_one.trans a
  have h := mass_mono I j
  have w := mass_one u n
  have y := (mem_ball.mp v).le
  by_cases d : DeepPoint x i
  · obtain ⟨G,z,m,e,_,_⟩ := d.chart
    by_cases t : G ∈ I
    · have q := cubic_interior G m i
      rw [e] at q
      apply (o.inside s a y t e i).trans
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) h) q (by positivity) (by positivity)
    have q := (l.outside s p v t m e j).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) w) (by positivity))
    apply (o.growth s a y i).trans
    apply (pow_le_pow_right₀ (by linarith : 1 ≤ 2*L) h).trans
    apply (pow_le_pow_left₀ (by positivity) (show 2*L ≤ 4*L by linarith) _).trans
    rw [show 16*L = 4*L*4 by ring,mul_pow (4*L),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) q
  have m := (Nat.div_pos p (period_pos H)).trans_le w
  have q : 1 ≤ 2 * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by rw [← mul_assoc]; exact le_of_not_gt d
  have k := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ mass n I from m)
  rw [pow_one] at k
  apply (o.growth s a y i).trans
  apply (pow_le_pow_right₀ (by linarith : 1 ≤ 2*L) h).trans
  apply (pow_le_pow_left₀ (by positivity) (show 2*L ≤ 8*L by linarith) _).trans
  rw [show 16*L = 8*L*2 by ring,mul_pow (8*L),mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (q.trans (mul_le_mul_of_nonneg_right k (by positivity)))

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
