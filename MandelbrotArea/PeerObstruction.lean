module

public import MandelbrotArea.PeerContainment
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
Two simultaneous necessary conditions for failure of coverage, uniform in every sufficiently late derivative record.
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

open Schottky

@[expose] public def predecessor (H : ↑components) (B : ℝ) :=
  ∃ G : ↑components, period G < period H ∧ dist (central G).val (central H).val * jac H < B

public lemma clear_of_no_predecessor (u : ¬predecessor H B) :
    clear (central H).val (B/jac H) (period H-1) := by
  intro z hz i h e
  obtain ⟨G,rfl,v⟩ := LocalSize.hit e
  have y := Nat.le_of_dvd (Nat.succ_pos _) v
  exact u ⟨G,by omega,(lt_div_iff₀ (jac_pos H)).mp (mem_ball.mp hz)⟩

public lemma forced (p : 0 < L) : ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ} {n : ℕ},
    ¬isolated c n L → ∀ H : ↑components, period H = n+1 →
      (central H).val ∈ piece c (n+1) L → predecessor H B := by
  obtain ⟨B,b,h⟩ := confined p
  refine ⟨B,b,?_⟩
  intro c n w H u v
  by_contra e
  have k := h (clear_of_no_predecessor e) (by rw [div_mul_cancel₀ _ (jac_pos H).ne'])
    (c:=c) (by rwa [u])
  rw [u,Nat.add_sub_cancel] at k
  exact w k.1

public theorem obstruction (a : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ c : ℂ, ¬Ample c → ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      encounter c n (32*A) (64*A+1) ∧
      ∀ H : ↑components, period H = n+1 → (central H).val ∈ piece c (n+1) (32*A) →
        predecessor H B := by
  obtain ⟨B,p,h⟩ := forced (show 0 < 32*A by positivity)
  refine ⟨B,p,?_⟩
  intro c u
  have q : ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ¬isolated c n (32*A) := by
    by_contra! w
    exact u (coverage a w)
  filter_upwards [q] with n v
  intro w
  exact ⟨earlier (by linarith only [a,w]) (by linarith only [a]) (by linarith) (v w),h (v w)⟩

public theorem records :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧ ∀ c : ℂ, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A (n+1)) ∧
      (Ample c ∨ ∀ᶠ n in atTop, Low c A (n+1) →
        encounter c n (32*A) (64*A+1) ∧
        ∀ H : ↑components, period H = n+1 → (central H).val ∈ piece c (n+1) (32*A) →
          predecessor H B) := by
  obtain ⟨A,a,q⟩ := frequent_low
  obtain ⟨B,b,h⟩ := obstruction (one_pos.trans_le a)
  refine ⟨A,B,a,b,?_⟩
  intro c s
  constructor
  · apply frequently_atTop.mpr
    intro k
    obtain ⟨m,l,v⟩ := frequently_atTop.mp (q c s) (k+1)
    exact ⟨m-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
  refine or_iff_not_imp_left.mpr ?_
  intro u
  filter_upwards [h c u] with n w
  exact fun z ↦ w z.bounded

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
