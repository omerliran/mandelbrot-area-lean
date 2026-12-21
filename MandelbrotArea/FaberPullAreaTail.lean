module

public import MandelbrotArea.FaberPullAreaInduct
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Estimate on the area missed by late inverse branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Susceptibility (tree at_zero)
open Periods.Distortion (ball_area)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- Failure to have inverse branches at all sufficiently late times. -/
@[expose] public def tail (c : ℂ) (R : ℝ) (n : ℕ) :=
  {x ∈ body c | ∀ k ≥ n, ¬ Good c k x R}

public lemma tail_mono (c : ℂ) (R : ℝ) : Monotone (tail c R) :=
  fun _ _ h _ m ↦ ⟨m.1,fun k b ↦ m.2 k (h.trans b)⟩

public lemma tail_subset (c : ℂ) (p : 0 < R) (n : ℕ) :
    tail c R n ⊆ past c n (fun j ↦ Real.sqrt R * cost c j) := by
  intro x e
  obtain ⟨j,i,b,_,q⟩ := (alternative c n x p).resolve_left (e.2 n le_rfl)
  exact past_mem e.1 b q

public lemma tail_bound {K : ℝ} (a : Regular c) (p : 0 < R) (b : 0 < K)
    (h : ∀ n : ℕ, ∀ r : ℝ, 0 < r → volume.real (visitors c n r) ≤ K*r) :
    volume (⋃ n, tail c R n) ≤ ENNReal.ofReal (K * (Real.sqrt R * ∑' j, cost c j)) := by
  rw [(tail_mono c R).measure_iUnion]
  refine iSup_le fun n ↦ (measure_mono (tail_subset c p n)).trans ?_
  have t := past_area (n:=n) b (fun j ↦ mul_pos (Real.sqrt_pos.mpr p) (a.pos j))
    (a.cost_sum.hasSum.mul_left _) (fun i _ ↦ h i)
  have e := ENNReal.ofReal_le_ofReal t
  rwa [measureReal_def,ENNReal.ofReal_toReal (past_finite c n _)] at e

@[expose] public def Frequent (c x : ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ᶠ n in atTop, Good c n x R

public lemma no_disk (c : ℂ) (p : 0 < R) :
    {x | ¬(x ∈ body c → Frequent c x)} ⊆ ⋃ n, tail c R n := by
  intro x h
  have v := not_imp.mp h
  have e : ∀ᶠ n in atTop, ¬ Good c n x R := by
    by_contra b
    exact v.2 ⟨R,p,b⟩
  obtain ⟨i,b⟩ := eventually_atTop.mp e
  exact mem_iUnion.mpr ⟨i,v.1,b⟩
end
end MandelbrotArea.Faber.Pull
