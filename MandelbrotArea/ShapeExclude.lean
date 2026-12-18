module

public import MandelbrotArea.ShapeBlocks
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
Uniform interpolation at multiples of the return time and exclusion at all other times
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public theorem blocks (l : 0 < L) (k : ℕ) (o : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      B ≤ R*jac H → Blocks H k L ε := by
  induction k generalizing ε with
  | zero =>
    obtain ⟨B,h,s⟩ := step o l
    refine ⟨B,h,fun {_ _} w v ↦ ⟨(s w v).regular,?_,?_⟩⟩
    · intro x _ y _ j t
      simp [Nat.eq_zero_of_le_zero t,o.le]
    intro x _ y _ j t
    omega
  | succ k ih =>
    have q := radius_pos l k
    let d := min (min 1 ε) (ε/2/(2*radius L k+1))
    have a : 0 < d := by unfold d; positivity
    have b : d ≤ 1 ∧ d ≤ ε := le_min_iff.mp (min_le_left _ _)
    have e : d*(2*radius L k+1) ≤ ε/2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    obtain ⟨B,p,u⟩ := ih a
    obtain ⟨C,_,v⟩ := step (half_pos o) (show 0 < L+radius L k+1 by positivity)
    exact ⟨max B C,p.trans_le (le_max_left _ _),fun {_ _} w f ↦
      advance (u w ((max_le_iff.mp f).1)) b.1 b.2 e (v w ((max_le_iff.mp f).2)) l⟩

public theorem Blocks.exclude (u : Blocks H k L ε)
    (t : ‖project H x‖ ≤ L) (v : ‖phase H x y‖ ≤ L)
    (e : ∀ j, 0 < j → j < k →
      ε < ‖(quad (project H x))^[j] (phase H x y) - phase H x y‖)
    (a : 0 < i) (b : i < period H*k) : (quad x)^[i] y ≠ y := by
  intro g
  have p := period_pos H
  have l : i / period H < k := (Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm])
  conv_lhs at g => rw [← Nat.mod_add_div i (period H)]
  rcases (i%period H).eq_zero_or_pos with j|j
  · rw [j,zero_add] at g
    have h := u.approx x t y v _ l.le
    rw [g,norm_sub_rev] at h
    have d : 0 < i / period H := by
      by_contra! f
      have r := Nat.mod_add_div i (period H)
      rw [j,Nat.eq_zero_of_le_zero f,mul_zero,add_zero] at r
      omega
    exact (e _ d l).not_ge h
  have h := u.avoid x t y v _ l _ j (Nat.mod_lt _ p)
  rw [g] at h
  exact h.not_ge v

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
