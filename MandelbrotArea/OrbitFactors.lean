module

public import MandelbrotArea.LocalFactors
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.CenterSeries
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Propagation of a common holomorphic factor along two orbit segments
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public lemma Vanishes.difference (b : Vanishes k (fun z ↦ f z - g z))
    (d : Vanishes k (fun z ↦ h z - j z))
    (a : AnalyticAt ℂ h 0) (v : AnalyticAt ℂ g 0) :
    Vanishes k fun z ↦ f z * h z - g z * j z :=
  ((b.times a).add (d.times v)).of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)

public lemma along (s : AnalyticAt ℂ g 0) (u : AnalyticAt ℂ f 0) (i : ℕ) :
    AnalyticAt ℂ (fun z ↦ point (g z) (f z) i) 0 ∧
    AnalyticAt ℂ (fun z ↦ mulAt (g z) (f z) i) 0 := by
  induction i with
  | zero => exact ⟨u,analyticAt_const⟩
  | succ i ih =>
    simp only [point_step,mulAt_step,quad]
    exact ⟨(ih.1.fun_pow 2).fun_add s,(analyticAt_const.fun_mul ih.1).fun_mul ih.2⟩

public lemma segment (s : AnalyticAt ℂ g 0) (u : AnalyticAt ℂ f 0) (v : AnalyticAt ℂ h 0)
    (t : Vanishes k (fun z ↦ f z - h z)) (i : ℕ) :
    Vanishes k (fun z ↦ point (g z) (f z) i - point (g z) (h z) i) ∧
    Vanishes k (fun z ↦ mulAt (g z) (f z) i - mulAt (g z) (h z) i) := by
  induction i with
  | zero =>
    refine ⟨t,fun _ ↦ 0,analyticAt_const,Eventually.of_forall fun z ↦ ?_⟩
    change (1:ℂ)-1 = _ * 0
    simp
  | succ i ih =>
    obtain ⟨a,b⟩ := along s u i
    obtain ⟨d,_⟩ := along s v i
    constructor
    · apply (ih.1.times (a.fun_add d)).of_eventuallyEq
      exact Eventually.of_forall fun w ↦ by simp only [point_step,quad]; ring
    have e := ih.1.difference ih.2 b d
    apply (e.times (show AnalyticAt ℂ (fun _ ↦ (2:ℂ)) 0 from analyticAt_const)).of_eventuallyEq
    exact Eventually.of_forall fun w ↦ by simp only [mulAt_step]; ring

end
end MandelbrotArea.Periods.Susceptibility
