module

public import MandelbrotArea.PerturbPrimitive
public import MandelbrotArea.PerturbCoverage
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Primitive towers and transported coverage at the same parameters
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm Round

public theorem ArbitrarilyDeep.primitive (t : ArbitrarilyDeep x) :
    PrimitiveInfinite x := by
  have a := t.recurs
  obtain ⟨K,b,k⟩ := t
  let W := K+1024
  have p : K < W := by unfold W;linarith
  have d : 1024 ≤ W := by unfold W;linarith
  have v : 1 ≤ neededSpacing K W := by
    unfold neededSpacing
    linarith only [show 0 ≤ 256*W^2*K by positivity]
  obtain ⟨n,m,u⟩ := Nat.exists_strictMono_subsequence
    (frequently_atTop'.mp (k (neededSpacing K W) v))
  have y (i : ℕ) := (u i).primitive a le_rfl d p
  have w (i : ℕ) := (u i).later le_rfl d p (u (i+1)) v (m (Nat.lt_succ_self i))
  refine ⟨fun i ↦ n i+1,fun i ↦ ball (0:ℂ) (extent x (n i) W),
    fun i ↦ output x (n i) W,fun _ _ j ↦ Nat.succ_lt_succ (m j),w,y,fun i ↦ ?_⟩
  exact Envelope.levels_nested (y i).level (y (i+1)).level (w i)

public theorem ArbitrarilyDeep.infinite (t : ArbitrarilyDeep x) :
    InfiniteReturns x := t.primitive.infinite

namespace Model
variable (A : Model H T e)

public theorem primitive (h : x ∈ closure attracting) (t : ArbitrarilyDeep x) :
    PrimitiveInfinite (A.transform x) := (A.deep h t).primitive

public theorem infinite (h : x ∈ closure attracting) (t : ArbitrarilyDeep x) :
    InfiniteReturns (A.transform x) := (A.deep h t).infinite

public theorem deep_coverage (h : x ∈ closure attracting) (t : ArbitrarilyDeep x)
    {C : ℕ → ↑components} (i : Injective C) (p : 0 < K)
    (m : δ*(1+‖e‖) ≤ 1-‖e‖) (b : ∀ j : ℕ, score x (C j) ≤ K*((j:ℝ)+1) ^ δ) :
    PrimitiveInfinite (A.transform x) ∧ Ample (A.transform x) :=
  ⟨A.primitive h t,A.coverage_of_power h t.infinite.exceptional_mem.2 i p m b⟩

end Model

end
end MandelbrotArea.Periods.Perturbation
