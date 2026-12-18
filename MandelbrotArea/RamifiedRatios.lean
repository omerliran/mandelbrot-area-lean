module

public import MandelbrotArea.RamifiedLift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Transport of all size comparisons on the marked orbit at once
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma one_zone : (1:ℂ) ∈ zone := by norm_num [zone]
public lemma one_band : (1:ℂ) ∈ band := by norm_num [band]
public lemma zero_disk : (0:ℂ) ∈ ball (0:ℂ) 8 := by norm_num

public lemma as_ratio (p : y ≠ 0) : (1 ≤ B*‖x/y‖) ↔ ‖y‖ ≤ B*‖x‖ := by
  rw [norm_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr p),one_mul]

public theorem comparisons (b' : 1 ≤ B) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {f g : ℂ → ℂ} {n : ℕ}, Lift f g n → comparable (f 1) (g 1) n B →
      ∀ x ∈ band, comparable (f x) (g x) n K := by
  obtain ⟨K,k,l⟩ := transport b'
  refine ⟨K,k,?_⟩
  intro f g n h p x m j v
  rcases j.eq_zero_or_pos with e|e
  · subst j
    exact le_mul_of_one_le_left (norm_nonneg _) k
  obtain ⟨a,u,w⟩ := h.ratio e v
  have y := (as_ratio (B := B) (x := atStep f g j 1) (h.start one_zone (e.trans v))).mpr (p j v)
  have d := l _ a u w y x m
  exact (as_ratio (h.start (band_zone m) (e.trans v))).mp d

public lemma inner_disk (m : x ∈ closedBall (0:ℂ) 1) : x ∈ ball (0:ℂ) 8 :=
  closedBall_subset_ball (by norm_num : (1:ℝ) < 8) m

public lemma Lift.center_comparable (h : Lift f g n) (l : b ≤ n)
    (e : ∀ i < b, atStep f g i 0 ≠ 0)
    (p : ∀ x ∈ band, comparable (f x) (g x) n K) :
    comparable (f 0) (g 0) b K := by
  intro i v
  have w (j : ℕ) (t : j < b) (x) (m : x ∈ closedBall (0:ℂ) 1) :
      atStep f g j x ≠ 0 := by
    by_cases z : x = 0
    · rw [z]; exact e _ t
    exact h.away ⟨z,mem_ball_zero_iff.mp (inner_disk m)⟩ (t.trans_le l)
  have u (x) (m : x ∈ closedBall (0:ℂ) 1) : g x ≠ 0 :=
    w 0 (by omega) x m
  have d : AnalyticOnNhd ℂ (fun x ↦ atStep f g i x/g x) (closedBall 0 1) :=
    fun x m ↦ (h.step_ana _ _ (inner_disk m)).div (h.ana _ (inner_disk m)) (u x m)
  have y := mem_closedBall_self (x := (0:ℂ)) (show (0:ℝ) ≤ 1 by norm_num)
  rw [← as_ratio (u _ y)]
  refine minimum (f := fun x ↦ atStep f g i x/g x) (x := 0) one_pos d (fun z m ↦ div_ne_zero (w i v z m) (u z m)) ?_ y
  intro x m
  rw [as_ratio (u _ (sphere_subset_closedBall m))]
  have a : ‖x‖ = 1 := by simpa using mem_sphere.mp m
  exact p _ ⟨a.ge,a.le.trans (by norm_num)⟩ i (v.trans_le l)

end
end MandelbrotArea.Periods.Ramified
