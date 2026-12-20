module

public import MandelbrotArea.TileGrowthFraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Increasing a positive share by passing to deeper levels
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- On arbitrarily high levels, at least a fixed positive fraction
of the tiles can be made as small as desired. -/
@[expose] public def SmallShare (c : ℂ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∃ q U V,
    Level c q U V ∧ N ≤ q ∧ fraction c q U t ≤ b

public theorem powers (s : InfiniteReturns c) (p : 0 ≤ b)
    (a : ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∃ q U V,
      Level c q U V ∧ N ≤ q ∧ fraction c q U t ≤ b)
    (l : 0 < t) (N m : ℕ) :
    ∃ q U V, Level c q U V ∧ N ≤ q ∧ fraction c q U t ≤ b^m := by
  induction m with
  | zero =>
    obtain ⟨q,U,V,h,v,_⟩ := a t l N
    exact ⟨q,U,V,h,v,by rw [pow_zero]; exact at_most_one ..⟩
  | succ m ih =>
    obtain ⟨q,U,V,h,v,H⟩ := ih
    obtain ⟨r,R,G⟩ := multiply h l
    obtain ⟨j,D⟩ := eventually_atTop.mp (divisibility s q)
    obtain ⟨n,P,Q,g,u,E⟩ := a r R (max N j)
    have d := D n (by omega) q le_rfl ⟨U,V,h⟩ ⟨P,Q,g⟩
    refine ⟨n,P,Q,g,by omega,(G g d).trans ?_⟩
    rw [pow_succ]
    exact mul_le_mul H E (by unfold fraction; positivity) (pow_nonneg p _)

/-- Any fixed positive share suffices to make the complementary
proportion arbitrarily small, possibly at much deeper levels. -/
public theorem infrequent (s : InfiniteReturns c) (e : SmallShare c) :
    Infrequent c := by
  obtain ⟨b,p,l,W⟩ := e
  intro N A t h
  have a : 0 < (N:ℝ) := by exact_mod_cast A
  obtain ⟨m,H⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(N:ℝ)) l
  obtain ⟨q,U,V,g,u,D⟩ := powers s p W h N m
  refine ⟨q,U,V,g,u,?_⟩
  have Z := D.trans H.le
  have R : 0 < (q:ℝ) := by exact_mod_cast g.pos
  rw [fraction,div_le_div_iff₀ R a,one_mul,mul_comm] at Z
  exact_mod_cast Z

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
