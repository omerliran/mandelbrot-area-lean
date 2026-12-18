module

public import MandelbrotArea.RadialSumRealizes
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

/-!
# Exactly one orbit per component over a nontrivial root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

variable {x y : ℂ × ℂ}

public lemma Realizes.arrives (u : Realizes p w x U) :
    ∃ F : ℂ → ℂ × ℂ, Tendsto F (𝓝 w) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 w, (F t).1 = extended U t ∧
        (t ∈ ball 0 1 → Attracts (F t).1 (F t).2 p) := by
  obtain ⟨F,a,b⟩ := u.branch
  have v : F w = x := by rw [← u.weight,a.base]
  have y := a.eq
  rw [u.weight] at y
  refine ⟨F,?_,?_⟩
  · rw [← v]
    have h := a.an
    rw [u.weight] at h
    exact h.continuousAt
  filter_upwards [b,y] with t e m
  refine ⟨e.symm,fun h ↦ ⟨u.pos,m.1,_,(state _ _ _).2,?_⟩⟩
  change ‖mulAt (F t).1 (F t).2 p‖ < 1
  rw [m.2]
  exact mem_ball_zero_iff.mp h

public theorem Realizes.oneOrbit (u : Realizes p w x U) (v : Realizes p w y U) :
    ∃ i < p, turn i x = y := by
  obtain ⟨F,a,h⟩ := u.arrives
  obtain ⟨G,b,l⟩ := v.arrives
  by_contra! d
  have o : ∀ᶠ t in 𝓝 w, ∀ i ∈ Finset.range p, turn i (F t) ≠ G t := by
    rw [eventually_all_finset]
    intro i k
    have z := ((turn_analytic i x).continuousAt.tendsto.comp a).sub b
    exact (z.eventually_ne (sub_ne_zero.mpr (d i (Finset.mem_range.mp k)))).mono
      fun t e ↦ sub_ne_zero.mp e
  obtain ⟨t,s,⟨j,f⟩,⟨k,g⟩,r⟩ := ((mem_closure_iff_frequently.mp (edge u.angle)).and_eventually
    (h.and (l.and o))).exists
  have e := j.trans k.symm
  have y := g s
  rw [← e] at y
  obtain ⟨i,w',b'⟩ := (f s).same_orbit y
  exact r i (Finset.mem_range.mpr w') (Prod.ext e b')

public theorem Realizes.distinct (u : Realizes p w x U) (a : i < p) (b : j < p)
    (e : turn i x = turn j x) : i = j := by
  have k : point x.1 x.2 i = point x.1 x.2 j := congrArg Prod.snd e
  exact le_antisymm (le_of_not_gt (fun h ↦ u.exact.distinct h a k.symm))
    (le_of_not_gt (fun h ↦ u.exact.distinct h b k))

/-- A polynomial test with the proper-period exclusions. -/
@[expose] public def points (p : ℕ) (w : ℂ) :=
  {x : ℂ × ℂ | ExactMark x.1 x.2 p ∧ mulAt x.1 x.2 p = w}

public theorem labeling (h : IsPrimitiveRoot w q) (a : 1 < q) (b : 0 < p) :
    ∃ F : ↑components → ℕ → ℂ × ℂ,
    (∀ U ∈ Collar.block p, ∀ i < p, Realizes p w (F U i) U) ∧
    (∀ U ∈ Collar.block p, ∀ i < p, ∀ j < p, F U i = F U j → i = j) ∧
    (∀ x ∈ points p w, ∃ U ∈ Collar.block p, ∃ i < p, F U i = x) := by
  choose z r using fun U ↦ origin U h a
  let x := fun U ↦ (extended U w,z U)
  have g (U) (i : U ∈ Collar.block p) : Realizes p w (x U) U :=
    (Collar.mem_block.mp i) ▸ r U
  refine ⟨fun U i ↦ turn i (x U),fun U e _ k ↦ (g U e).rotate k,
    fun U e _ k _ j ↦ (g U e).distinct k j,?_⟩
  intro y l
  obtain ⟨V,s⟩ := component ⟨h.norm'_eq_one (zero_lt_one.trans a).ne',h.ne_one a⟩ b l.1 l.2
  exact ⟨V,Collar.mem_block.mpr s.index,(g V (Collar.mem_block.mpr s.index)).oneOrbit s⟩

end
end MandelbrotArea.Periods.RadialSum
