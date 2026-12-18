module

public import MandelbrotArea.PhaseSegment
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
# Comparing derivatives at the ends of a chain

No orbit length occurs in the bound. Only the number of steps in
the chain and the ratio of the step length to the clearance matter.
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

public lemma subdivision (q : ℕ) (B : ℝ) :
    ∃ i : ℕ, 256*(localCost q B * localCost q B) ≤ (2:ℝ)^i := by
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (256*(localCost q B * localCost q B))
    (show (1:ℝ) < 2 by norm_num)
  exact ⟨i,h.le⟩

public def parts (q : ℕ) (B : ℝ) : ℕ := 2^(subdivision q B).choose

public theorem Landing.transfer (h : Landing c x n) (p : 0 < R)
    (v : Guard c n R q y) (a : Balance c x n B y) (w : dist y z ≤ R/16) :
    ‖mulAt c y n‖ ≤ 2^parts q B*‖mulAt c z n‖ := by
  let k := (subdivision q B).choose
  let r := (R/4)/(4*(localCost q B*localCost q B))
  have t := one_pos.trans_le (localCost_one a.one q)
  have d : 0 < r := by unfold r; positivity
  have u : Walk (fun q ↦ dist y q + dist q z ≤ dist y z) (r/16) y z (2^k) := by
    apply Walk.segment _ (fun _ e ↦ e)
    apply w.trans
    have o : 256*(localCost q B * localCost q B) ≤ (2:ℝ)^k := (subdivision q B).choose_spec
    refine le_trans ?_ (mul_le_mul_of_nonneg_right o (by positivity))
    unfold r
    field_simp
    linarith
  apply u.ratio (f:=fun z ↦ mulAt c z n)
  intro v₁ _ v₂ h₂ s
  have i : InjOn ((quad c)^[n]) (ball v₂ r) :=
    h.segment p v a (by linarith only [h₂,w,p,dist_nonneg (x:=v₂) (y:=z)])
  have j := (physical_growth (z:=v₁) ((iterate_entire c n).mono (subset_univ _))
    i (by linarith only [s,d])).2
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv] at j
  exact j

@[expose] public def lengthCost (q : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => B
  | m+1 => 2^parts q B * lengthCost q (localCost q B) m

public lemma lengthCost_one (b : 1 ≤ B) (m : ℕ) : 1 ≤ lengthCost q B m := by
  induction m generalizing B with
  | zero => exact b
  | succ i ih =>
    rw [lengthCost]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (ih (localCost_one b _))

public theorem Landing.chain (h : Landing c x n) (p : 0 < R)
    (v : Walk (Guard c n R q) (R/16) y z m) (a : Balance c x n B y) :
    ‖mulAt c y n‖ ≤ lengthCost q B m * ‖mulAt c z n‖ ∧
    ∀ i < n, ‖(quad c)^[i] x‖ ≤ lengthCost q B m * ‖(quad c)^[i] z‖ := by
  induction v generalizing B with
  | nil y u =>
    rw [lengthCost]
    refine ⟨le_mul_of_one_le_left (norm_nonneg _) a.one,fun i l ↦ ?_⟩
    have t : (quad c)^[i] y ≠ 0 := fun e ↦
      u.avoid i l y (mem_ball_self p) e
    simpa only [one_mul] using h.compare h.start a l t
  | @cons y z w m u e v ih =>
    have d := h.transfer p u a e
    obtain ⟨j,b⟩ := ih (h.spread p u a (by rw [dist_comm]; linarith only [p,e]))
    rw [lengthCost]
    constructor
    · rw [mul_assoc]
      exact d.trans (mul_le_mul_of_nonneg_left j (by positivity))
    intro i l
    apply (b i l).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact le_mul_of_one_le_left (zero_le_one.trans (lengthCost_one (localCost_one a.one q) _))
      (one_le_pow₀ (by norm_num))

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
