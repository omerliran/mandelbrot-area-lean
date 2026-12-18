module

public import MandelbrotArea.CubicCycles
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
# Keeping earlier centers and later centers on different scales

For a center of period p inspect the centers of periods at most n.
The comparison radius is multiplied by (1 + floor(p/q))² at period q.
This weight does not grow with the number of complete circuits n/p.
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

@[expose] public def SeparatedAt (c : ℂ) (H : ↑components) (n : ℕ) (R : ℝ) :=
  ∀ G : ↑components, G ≠ H → period G ≤ n →
    16 * (((period H/period G+1:ℕ):ℝ))^2 * R ≤ dist c (central G).val

public lemma div_span (H G : ↑components) (n : ℕ) (e : period H ≤ n) :
    n / period G ≤ (period H / period G + 1) * (2*(n/period H)) := by
  have a := period_pos H
  have b := period_pos G
  have m := Nat.div_add_mod n (period H)
  have j := Nat.mod_lt n a
  have v := Nat.div_add_mod (period H) (period G)
  have l := Nat.mod_lt (period H) b
  have s : period H ≤ (period H / period G + 1) * period G := by
    rw [add_mul,one_mul,mul_comm]
    omega
  have p : n ≤ period H * (2*(n/period H)) := by
    have h : 1 ≤ n / period H := (Nat.le_div_iff_mul_le a).mpr (by simpa)
    have z := Nat.mul_le_mul_left (period H) h
    rw [mul_one] at z
    rw [two_mul,mul_add]
    omega
  have q := Nat.div_mul_le_self n (period G)
  apply Nat.le_of_mul_le_mul_right _ b
  exact q.trans (p.trans ((Nat.mul_le_mul_right _ s).trans_eq (by ring)))

public lemma SeparatedAt.elsewhere (l : SeparatedAt c H n R) (s : c ∉ attracting)
    (v : x ∈ ball c R) {G : ↑components} (t : G ≠ H) (j : period G ≤ n)
    (b : ‖z‖ < 1) (e : Dirichlet.g G z = x) :
    1/2 ≤ ‖z‖^(period H/period G+1) := by
  by_contra! h
  obtain ⟨u,y⟩ := depth h
  have w := (center_distance s G b).trans
    (mul_le_mul_of_nonneg_right (stretch_cost u y) dist_nonneg)
  rw [e] at w
  have a : dist c x < R := by rwa [dist_comm,← mem_ball]
  exact (l G t j).not_gt (w.trans_lt (mul_lt_mul_of_pos_left a (by positivity)))

public lemma SeparatedAt.other (l : SeparatedAt c H n R) (s : c ∉ attracting)
    (p : period H ≤ n) (v : x ∈ ball c R) {G : ↑components} (t : G ≠ H)
    (b : ‖z‖ < 1) (e : Dirichlet.g G z = x) :
    1 ≤ 4^(n/period H) * (((n:ℝ)+1)^3 * ‖dyn x n‖) := by
  have w := cubic_interior G b n
  rw [e] at w
  by_cases j : period G ≤ n
  · have a := l.elsewhere s v t j b e
    have y := pow_le_pow_of_le_one (norm_nonneg _) b.le (div_span H G n p)
    rw [pow_mul] at y
    have k := (pow_le_pow_left₀ (by norm_num) a (2*(n/period H))).trans (y.trans w)
    rw [pow_mul,show ((1:ℝ)/2)^2 = 4⁻¹ by norm_num,inv_pow,← one_div,
      div_le_iff₀ (by positivity),mul_comm] at k
    exact k
  rw [Nat.div_eq_of_lt (not_le.mp j),pow_zero] at w
  exact w.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

public lemma SeparatedAt.shorter (l : SeparatedAt c H n R) (s : c ∉ attracting)
    (p : period H ≤ n) (v : x ∈ ball c R) (j : i < period H) :
    1 ≤ 2 * ((i:ℝ)+1)^3 * ‖dyn x i‖ := by
  by_contra! h
  obtain ⟨G,z,b,e,m,d⟩ := DeepPoint.chart (x:=x) (n:=i) h
  have k : period G ≤ i := by simpa using (Nat.le_div_iff_mul_le (period_pos G)).mp m
  have t : G ≠ H := fun a ↦ by subst G; omega
  have w := l.elsewhere s v t (by omega) b e
  have a := cubic_interior G b i
  rw [e] at a
  have y := pow_le_pow_of_le_one (norm_nonneg _) b.le
    ((Nat.div_le_div_right j.le).trans (Nat.le_succ (period H/period G)))
  linarith only [a,h,w.trans y]

end
end MandelbrotArea.Periods.Renorm.Visits
