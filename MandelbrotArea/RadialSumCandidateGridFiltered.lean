module

public import MandelbrotArea.RadialSumCandidateGridAdaptiveFinal
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orbit certificates for prescribed sets of periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

open scoped Classical

@[expose] public def once (p : ℕ) := decide (2 < p ∧ 2 ∣ p ∧ ¬ 4 ∣ p)
@[expose] public def eight (p : ℕ) := decide (8 ∣ p)

@[expose] public def adaptive (h : ℕ) (u : Seed) :=
  Adaptive.visit h u.c u.t (Adaptive.frame h u.c) u.n

public theorem adaptive_sound (h : ℕ) : Sound (fun _ ↦ True) h (adaptive h) := by
  intro u a
  obtain ⟨v,w,q⟩ := Adaptive.trajectory (Adaptive.initial h u.c) a
  rw [zero_add] at w
  obtain ⟨M,g,l⟩ := Adaptive.witness w q
  exact ⟨trivial,Adaptive.hit g l,Adaptive.hit g.conjugate l⟩

public abbrev Selected (s : ℕ → Bool) (P : ℕ → Prop) :=
  PacketFor (fun U ↦ s (period U) = true) P

public theorem selected {s : ℕ → Bool} {P : ℕ → Prop} {us : List Seed}
    {F : Seed → Bool} {X Y : ℤ} {h t : ℕ} (q : Sound P h F)
    (k : testFor s h F X Y us = true ∧ total us = t) : Selected s P h X Y t :=
  packetFor (fun _ e ↦ e) q k

public theorem single {s : ℕ → Bool} {P : ℕ → Prop} {u : Seed}
    {F : Seed → Bool} {X : ℤ} {h t : ℕ} (q : Sound P h F)
    (a : F u = true ∧ s (u.n+1) = true ∧ X + margin h < u.c.x ∧ 2*t = u.t) :
    Selected s P h X (u.c.x+margin h) t := by
  obtain ⟨A,⟨U,p,b,c⟩,_⟩ := q u a.1
  have l := a.2.2.1
  have v : cut h X + radius h < (u.c.val h).re := by
    rw [← cut_shift]
    exact div_lt_div_of_pos_right (by exact_mod_cast l) (pos h)
  rw [dist_eq_norm] at c
  have r := (Complex.abs_re_le_norm _).trans c
  rw [Complex.sub_re] at r
  refine ⟨by omega,{U},?_,?_⟩
  · intro V m
    have z := Finset.mem_singleton.mp m
    subst V
    refine ⟨(show s (period U) = true by rw [p]; exact a.2.1),p.symm ▸ A,?_⟩
    rw [Inside,cut_shift]
    change _ ∧ _ ≤ (u.c.val h).re + _
    constructor <;> linarith [(abs_le.mp r).1,(abs_le.mp r).2]
  rw [Finset.sum_singleton]
  rw [← a.2.2.2,mass] at b
  push_cast at b
  unfold mass
  rw [← mul_assoc,← mul_div_assoc]
  exact b

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
