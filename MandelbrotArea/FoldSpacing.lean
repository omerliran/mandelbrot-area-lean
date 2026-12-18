module

public import MandelbrotArea.FoldRadius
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
Spacing using a separate choice at each step of the critical orbit.
The pullback test is required only where the omitted preimages have a
multiplicative gap.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

@[expose] public def Target (a : ℂ) (n i : ℕ) (L : ℝ) :=
  ∃ y : ℂ, y ≠ 0 ∧ Earlier a (n-i) y ∧ |Real.log (‖critical i a‖/‖y‖)| ≤ L

@[expose] public def Choice (a : ℂ) (n : ℕ) (L : ℝ) (m : ℕ) :=
  ∀ i, i+1 < n → Target a n i L ∨ Sparse a i (2*‖critical i a‖) m

@[expose] public def factorCost (L : ℝ) (m : ℕ) :=
  10^8 * (L+12) + 4*loss m

public lemma cost_one (l : 0 ≤ L) (m : ℕ) : 1 ≤ factorCost L m := by
  unfold factorCost
  linarith only [loss_one m,l]

public lemma regular_estimate (l : 0 ≤ L) (h : Nearest a n r)
    (s : Target a n i L ∨ Sparse a i (2*‖critical i a‖) m)
    (k : i+1 < n) (t : x ∈ ball a (r/factorCost L m)) :
    ‖(quad a)^[i] x‖ ≤ 3*‖critical i a‖ := by
  have p := h.positive
  have q := one_pos.trans_le (cost_one l m)
  have b := (lt_div_iff₀ q).mp (mem_ball.mp t)
  unfold factorCost at b
  rcases s with u|u
  · apply h.at_target l k u
    rw [mem_ball,lt_div_iff₀ (by linarith),safe]
    linarith only [b,mul_nonneg (dist_nonneg (x:=x) (y:=a))
      (zero_le_one.trans (loss_one m))]
  have e := norm_pos_iff.mpr (h.first.earlier i (by omega))
  refine (bounded e u (r:=r) (fun y w ↦ h.minimum y ⟨i,by omega,w⟩) ?_).trans (by linarith)
  rw [mem_ball,lt_div_iff₀ (by linarith only [loss_one m])]
  linarith only [b,mul_nonneg (dist_nonneg (x:=x) (y:=a))
    (by linarith : 0 ≤ L+12)]

public lemma Choice.estimate (l : 0 ≤ L) (h : Nearest a n r) (s : Choice a n L m)
    (k : i+1 < n) (t : x ∈ ball a (r/factorCost L m)) :
    ‖(quad a)^[i] x‖ ≤ 3*‖critical i a‖ := regular_estimate l h (s i k) k t

public theorem Choice.inject (l : 0 ≤ L) (h : Nearest a n r) (s : Choice a n L m) :
    InjOn ((quad a)^[n]) (ball a (r/factorCost L m/(4*32))) := by
  have v := cost_one l m
  apply inject_of_moduli (div_pos h.positive (one_pos.trans_le v)) (by norm_num)
  · intro i k
    rw [← critical_eq]
    exact h.first.earlier _ k
  intro i k z t
  exact h.extend_moduli k (ball_subset_ball (div_le_self h.positive.le v) t)
    (fun _ b ↦ s.estimate l h b t)

public theorem Choice.spacing (l : 0 ≤ L) (h : Nearest a n r) (s : Choice a n L m) :
    Spaced a n (128*factorCost L m) := by
  intro z b e
  obtain ⟨y,w,d⟩ := h.attains
  refine ⟨y,w,?_⟩
  rw [d]
  have t := one_pos.trans_le (cost_one l m)
  have p : 0 < r/factorCost L m/(4*32) := by have := h.positive; positivity
  have q : r/factorCost L m/(4*32) ≤ dist z a := by
    by_contra! j
    exact e (s.inject l h (mem_ball.mpr j) (mem_ball_self p)
      (b.trans (h.first.hit.symm.trans (critical_eq _ _))))
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ t] at q
  linarith only [q]

public theorem separation (o : 0 < R) (w : clear a R n) (k : critical n a = 0)
    (z : critical n b = 0) (e : b ≠ a) (l : 0 ≤ L) (s : Choice a n L m) :
    R ≤ Preimages.cost (128*factorCost L m)*dist b a := by
  have p : 0 < n := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at k z
    exact e (z.trans k.symm)
  have u : FirstHit a n := ⟨k,w _ (mem_ball_self o)⟩
  obtain ⟨H,rfl,t⟩ := Sublevel.exact_center u
  obtain ⟨r,h⟩ := nearest_exists u p (by
    have y := before H (Dirichlet.center_in H)
    rwa [t,Nat.add_sub_cancel] at y)
  have y := Preimages.compare (H:=H) (b:=b) (B:=128*factorCost L m) o
  rw [t,Nat.add_sub_cancel] at y
  exact y w z e (by linarith only [cost_one l m]) (s.spacing l h)

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
