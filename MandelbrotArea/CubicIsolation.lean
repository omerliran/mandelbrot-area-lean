module

public import MandelbrotArea.CubicHarnack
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
# Removing one zero at an isolated center

The disk may cross many component boundaries. The hypothesis restricts
only the positions and periods of other centers.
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

@[expose] public def Alone (c : ℂ) (H : ↑components) (R : ℝ) :=
  ∀ G : ↑components, G ≠ H → period G ≤ period H →
    16 * ((period H/period G:ℕ):ℝ)^2 * R ≤ dist c (central G).val

public lemma outside_component (s : c ∉ attracting) (H : ↑components) : c ∉ H.val :=
  fun w ↦ s (by rw [← components_cover]; exact mem_iUnion.mpr ⟨_,w⟩)

public lemma center_dist_pos (s : c ∉ attracting) (H : ↑components) :
    0 < dist c (central H).val := dist_pos.mpr fun e ↦
  outside_component s H (e.symm ▸ Dirichlet.center_in H)

public lemma component_increment (H : ↑components) (s : c ∉ H.val) (h : ‖z‖ ≤ 1/2) :
    dist (Dirichlet.g H z) (central H).val ≤ 16 * dist c (central H).val * ‖z‖ := by
  have u : Univalent.Sheet (Dirichlet.g H) :=
    ⟨(inverseBranch (central H)).analytic,(inverseBranch (central H)).injective⟩
  have t : c ∉ Dirichlet.g H '' ball 0 1 := by
    rw [Dirichlet.image]
    exact s
  have m := u.increment t (show ‖z‖ < 1 by linarith)
  rw [show Dirichlet.g H 0 = (central H).val from (inverseBranch (central H)).center,
    dist_comm _ c] at m
  have k : Univalent.stretch ‖z‖ - 1 ≤ 16 * ‖z‖ := by
    have l : 1/2 ≤ 1-‖z‖ := by linarith
    rw [Univalent.stretch,div_pow,sub_le_iff_le_add,div_le_iff₀
      (sq_pos_of_pos (by linarith : 0 < 1-‖z‖))]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) l 2) (norm_nonneg z)]
  exact m.trans ((mul_le_mul_of_nonneg_right k dist_nonneg).trans_eq (by ring))

public lemma disk_increment (s : c ∉ attracting) (H : ↑components) (h : ‖z‖ ≤ 1/2) :
    dist (Dirichlet.g H z) (central H).val ≤ 16 * dist c (central H).val * ‖z‖ :=
  component_increment H (outside_component s H) h

public lemma Alone.deep (l : Alone c H R) (s : c ∉ attracting) (h : x ∈ ball c R)
    (a : DeepPoint x (period H)) :
    dist x (central H).val ≤ 16*dist c (central H).val *
      (((period H:ℝ)+1)^3 * ‖dyn x (period H)‖) := by
  obtain ⟨G,z,d,rfl,t,b⟩ := a.chart
  have e : G = H := by
    by_contra u
    have q : period G ≤ period H := by simpa using (Nat.le_div_iff_mul_le (period_pos G)).mp t
    have y := (center_distance s G d).trans
      (mul_le_mul_of_nonneg_right (stretch_cost t b) dist_nonneg)
    have j : dist c (Dirichlet.g G z) < R := by rwa [dist_comm,← mem_ball]
    exact (l G u q).not_gt (y.trans_lt (mul_lt_mul_of_pos_left j (by positivity)))
  subst G
  have v := cubic_interior H d (period H)
  rw [Nat.div_self (period_pos H),pow_one] at v
  unfold DeepPoint at a
  exact (disk_increment s H (by linarith only [v,a] : ‖z‖ ≤ 1/2)).trans
    (mul_le_mul_of_nonneg_left v (by positivity))

public theorem Alone.bound (l : Alone c H R) (s : c ∉ attracting)
    (d : dist c (central H).val < R) (h : x ∈ ball c R) :
    dist x (central H).val ≤ 16 * R * ((period H:ℝ)+1)^3 * ‖dyn x (period H)‖ := by
  by_cases w : DeepPoint x (period H)
  · refine (l.deep s h w).trans ?_
    rw [mul_assoc (16*R)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d.le (by norm_num)) (by positivity)
  have k : 1 ≤ 2 * ((period H:ℝ)+1)^3 * ‖dyn x (period H)‖ := le_of_not_gt w
  have p := mem_ball.mp h
  have a := (dist_triangle x c (central H).val).trans (add_le_add p.le d.le)
  have t : 0 ≤ R := dist_nonneg.trans p.le
  linarith only [a,mul_le_mul_of_nonneg_left k t,t]

end
end MandelbrotArea.Periods.Renorm.Visits
