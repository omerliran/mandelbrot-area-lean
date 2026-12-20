module

public import MandelbrotArea.SurgeryRootFloorPointCost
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
# Uniformly bounded finite pasts
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

public lemma avoid_prefix (s : InfiniteReturns c) (h : ¬Light c x) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, dist (critical i c) x ≤ r → m ≤ i := by
  let F := (fun i ↦ critical i c) '' (Finset.range m : Set ℕ)
  have p : x ∉ F := by
    rintro ⟨i,_,rfl⟩
    exact h (postcritical s i)
  have a : IsClosed F := ((Finset.range m).finite_toSet.image _).isClosed
  obtain ⟨r,b,f⟩ := isOpen_iff.mp a.isOpen_compl x p
  refine ⟨r/2,half_pos b,?_⟩
  intro i e
  by_contra! t
  exact f (mem_ball.mpr (e.trans_lt (half_lt_self b))) ⟨i,Finset.mem_range.mpr t,rfl⟩

/-- A uniform bound independent of the length of the past. We can
also take the endpoint arbitrarily close to the given point. -/
public theorem heavy_pasts (s : InfiniteReturns c) (h : ¬Light c x) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ i : ℕ, m ≤ i ∧ dist (critical i c) x < δ ∧ pastCost c (recent c i) m ≤ B := by
  have t := h
  unfold Light at t
  push Not at t
  obtain ⟨ε,e,T⟩ := t
  refine ⟨1/ε,by positivity,?_⟩
  intro m δ p
  obtain ⟨r,f,G⟩ := at_sample s (heavy_mem s h) m
  obtain ⟨R,d,g⟩ := avoid_prefix s h m
  obtain ⟨n,I,a,l⟩ := (T (min r (min R (δ/2))) (by positivity)).exists
  have u (i) (b : i ∈ I) := (le_min_iff.mp (a i b).2)
  have v (i) (b : i ∈ I) := le_min_iff.mp (u i b).2
  have t (i) (b : i ∈ I) := g i (v i b).1
  have A := G.past s (I:=I) (n:=n) fun i b ↦ ⟨t i b,(a i b).1,(u i b).1⟩
  by_contra! j
  have L : (∑ i ∈ I, ‖dyn c i‖⁻¹) * (1/ε) ≤ weights c n := by
    rw [Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum fun i b ↦ mul_le_mul_of_nonneg_left
      (j i (t i b) ((v i b).2.trans_lt (half_lt_self p))).le (by positivity)) A
  rw [← mul_div_assoc,mul_one,div_le_iff₀ e,mul_comm] at L
  exact l.not_ge L

end
end MandelbrotArea.Periods.Surgery.RootFloor
