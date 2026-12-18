module

public import MandelbrotArea.MotionRoute
public import MandelbrotArea.LimitedDisk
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
# A chain in the plane avoiding preimages of zero

Normalize each intermediate iterate by its value at the chosen
landing. The normalized iterate omits zero and hits one at most q
times in each vertex disk. The estimate holds for every earlier phase.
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

public structure Landing (c x : ℂ) (n : ℕ) : Prop where
  zero : (quad c)^[n] x = 0
  reg : mulAt c x n ≠ 0

public structure Guard (c : ℂ) (n : ℕ) (R : ℝ) (q : ℕ) (y : ℂ) : Prop where
  avoid : ∀ i < n, ∀ z ∈ ball y R, (quad c)^[i] z ≠ 0
  last : ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ z ∈ ball y R, (quad c)^[n] z = 0 → z ∈ I

@[expose] public def phase (c x : ℂ) (i : ℕ) (z : ℂ) :=
  (quad c)^[i] z / (-(quad c)^[i] x)

public structure Balance (c x : ℂ) (n : ℕ) (B : ℝ) (y : ℂ) : Prop where
  one : 1 ≤ B
  upper : ∀ i < n, ‖phase c x i y‖ ≤ B
  lower : ∀ i < n, ‖(phase c x i y)⁻¹‖ ≤ B

namespace Landing
variable (h : Landing c x n)
include h

public lemma earlier (l : i < n) : (quad c)^[i] x ≠ 0 :=
  fun e ↦ h.reg (precritical_zero l e)

public lemma limited (a : Guard c n R q y) (l : i < n) :
    Limited (phase c x i) y R q := by
  have b := neg_ne_zero.mpr (h.earlier l)
  obtain ⟨I,t,includeHit⟩ := a.last
  refine ⟨fun z _ ↦ (iterate_entire c i z (mem_univ _)).div_const,
    fun z v ↦ div_ne_zero (a.avoid _ l _ v) b,I,t,?_⟩
  intro z v r
  have e := (div_eq_one_iff_eq b).mp r
  have u : (quad c)^[i+1] z = (quad c)^[i+1] x := by
    rw [iterate_succ_apply',iterate_succ_apply',e,quad,quad,neg_sq]
  have k : (quad c)^[n] z = 0 := by
    rw [← Nat.sub_add_cancel l,iterate_add_apply,u,← iterate_add_apply,
      Nat.sub_add_cancel l,h.zero]
  exact includeHit _ v k

public lemma start : Balance c x n 1 x := by
  have a (i) (l : i < n) : phase c x i x = -1 := by
    rw [phase,div_neg,div_self (h.earlier l)]
  exact ⟨le_rfl,fun i l ↦ by rw [a i l]; simp,fun i l ↦ by rw [a i l]; simp⟩

public lemma spread (p : 0 < R) (a : Guard c n R q y) (d : Balance c x n B y)
    (l : dist z y ≤ R/2) : Balance c x n (localCost q B) z := by
  exact ⟨localCost_one d.one _,
    fun i u ↦ (h.limited a u).local_bound p l d.one (d.upper i u),
    fun i u ↦ (h.limited a u).inv.local_bound p l d.one (d.lower i u)⟩

end Landing

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
