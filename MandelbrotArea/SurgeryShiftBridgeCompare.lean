module

public import MandelbrotArea.SurgeryShiftBridgeTransport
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
# Comparing a moving root with the marked orbit at a contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

public lemma Track.compare (u : Track m₀ Y) (h : Punctures.Core m₀.c m₀.R r m₀.D m₀.H)
    (p : x ∈ closedBall m₀.c r) (q : z ∈ closedBall m₀.c r) (k : 1 ≤ K)
    (a : AnalyticOnNhd ℂ f (ball m₀.c m₀.R)) (t : ∀ v ∈ ball m₀.c m₀.R, f v ∉ marks v m₀.n)
    (v : dist x (f x) ≤ K * dist (Y x) (f x)) :
    dist z (f z) ≤ Punctures.cost m₀.H K * dist (Y z) (f z) := by
  by_cases e : Y x = x
  · have g : Y z = z := by
      by_contra w
      exact u.sep (Z:=id) (Or.inl rfl) (h.inside p) (h.inside q) w e
    rw [g]
    exact le_mul_of_one_le_left dist_nonneg (cost_one k _)
  rw [dist_eq_norm,dist_eq_norm] at v ⊢
  exact (Rescaling.carry (f:=fun w ↦ w-f w) (g:=fun w ↦ Y w-f w)
    h p q k (analyticOnNhd_id.fun_sub a) (u.ana.fun_sub a)
    (fun _ j ↦ sub_ne_zero.mpr (fun b ↦ t _ j (b ▸ mem_insert _ _)))
    (fun _ j ↦ sub_ne_zero.mpr (fun b ↦ t _ j (b ▸ u.mem j)))
    (fun _ j b ↦ u.sep (Z:=id) (Or.inl rfl) j (h.inside p) e (sub_left_inj.mp b.symm))).upper v

public lemma Track.contact (u : Track m₀ Y)
    (h : Punctures.Core m₀.c m₀.R r m₀.D m₀.H) (l : m₀.r ≤ r)
    (k : 1 ≤ T) (b : 1 ≤ B) (d : Displaced m₀ T)
    (w : dist m₀.c (m₀.g m₀.c) ≤ B*dist m₀.c (m₀.Q m₀.c)) :
    dist m₀.a (m₀.Q m₀.a) ≤
      Punctures.cost m₀.H (2*T*B) * dist (Y m₀.a) (m₀.Q m₀.a) := by
  have o := one_pos.trans_le k
  have j := closedBall_subset_closedBall l m₀.center
  have p := closedBall_subset_closedBall l m₀.loc
  have y : 1 ≤ 2*T*B := one_le_mul_of_one_le_of_one_le (by linarith only [k]) b
  rcases le_total (dist (Y m₀.c) (m₀.g m₀.c)) (dist (Y m₀.c) (m₀.Q m₀.c)) with e|e
  · refine u.compare h j p y m₀.ana m₀.protectedQ ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : 0 ≤ 2*T) b) dist_nonneg)
    unfold Displaced at d
    linarith only [d,mul_le_mul_of_nonneg_left e o.le,
      mul_le_mul_of_nonneg_left
        (dist_triangle_left (m₀.g m₀.c) (m₀.Q m₀.c) (Y m₀.c)) o.le]
  rw [← m₀.target]
  refine u.compare h j p y m₀.last m₀.protectedG (w.trans ?_)
  unfold Displaced at d
  rw [mul_right_comm _ B,mul_comm _ B]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans b)
  linarith only [d,mul_le_mul_of_nonneg_left e o.le,
    mul_le_mul_of_nonneg_left (dist_triangle_left (m₀.g m₀.c) (m₀.Q m₀.c) (Y m₀.c)) o.le]

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
