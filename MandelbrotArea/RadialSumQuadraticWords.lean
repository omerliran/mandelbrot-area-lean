module

public import MandelbrotArea.RadialSumQuadraticBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Quadratic charts indexed by arbitrary finite strings of attachments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public abbrev Path := List Turn

@[expose] public def march (u : Pair) : Path → Pair
  | [] => u
  | w :: l => march (shift w u) l

@[expose] public def cut (n : ℕ) (u : Pair) (l : Path) : ℝ :=
  if l.length < n then energy (march u l) else 0

@[expose] public def partialValue (n : ℕ) (u : Pair) := ∑' l, cut n u l

public lemma cut_ge (n : ℕ) (u : Pair) : 0 ≤ cut n u := by
  intro l
  rw [Pi.zero_apply,cut]
  split
  · exact energy_ge _
  · exact le_rfl

public lemma cut_le (n : ℕ) (u : Pair) (l : Path) :
    cut n u l ≤ energy (march u l) := by
  rw [cut]
  split
  · exact le_rfl
  · exact energy_ge _

private lemma grow {f : Path → ℝ} {x : ℝ}
    (h : HasSum (fun l : Turn × Path ↦ f (l.1 :: l.2)) x) :
    HasSum f (f []+x) := by
  have e : Injective (fun l : Turn × Path ↦ l.1 :: l.2) :=
    fun _ _ y ↦ Prod.ext (List.cons.inj y).1 (List.cons.inj y).2
  have t : HasSum (fun l : Path ↦ if l = [] then 0 else f l) x := by
    apply (e.hasSum_iff ?_).mp
    · exact h.congr_fun fun l ↦ by simp
    rintro (_|⟨w,l⟩) a
    · simp
    exact (a ⟨(w,l),rfl⟩).elim
  refine ((hasSum_ite_eq ([] : Path) (f [])).add t).congr_fun ?_
  rintro (_|⟨w,l⟩) <;> simp

public theorem partial_step (n : ℕ) (u : Pair)
    (a : ∀ v, Summable (cut n v))
    (b : Summable (fun w ↦ partialValue n (shift w u))) :
    HasSum (cut (n+1) u) (energy u + ∑' w, partialValue n (shift w u)) := by
  let f (p : Turn × Path) := cut n (shift p.1 u) p.2
  have y : Summable f := (summable_prod_of_nonneg (f:=f) (fun p ↦ cut_ge n (shift p.1 u) p.2)).mpr
    ⟨fun w ↦ a (shift w u),b⟩
  have r : HasSum f (∑' w, partialValue n (shift w u)) :=
    y.hasSum_iff.mpr y.tsum_prod
  have e : cut (n+1) u [] = energy u := by simp [cut,march]
  rw [← e]
  apply grow
  refine r.congr_fun ?_
  rintro ⟨w,l⟩
  simp [f,cut,march]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
