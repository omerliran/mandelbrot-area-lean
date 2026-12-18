module

public import MandelbrotArea.RadialSumLogGapFourier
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
# Analytic motions of all nonzero periodic points at c equal to zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Gap

open Polynomial

public lemma zero_orbit (z : ℂ) (i : ℕ) : (quad 0)^[i] z = z^(2^i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply',ih,quad,add_zero,pow_succ (2:ℕ),pow_mul]

public lemma zero_weight (z : ℂ) (i : ℕ) :
    mulAt 0 z i = ((2^i:ℕ):ℂ)*z^(2^i-1) := by
  have b := (state 0 z i).2
  have e : (quad 0)^[i] = fun w : ℂ ↦ w^(2^i) := funext fun w ↦ zero_orbit w i
  rw [e] at b
  exact b.unique (hasDerivAt_pow _ _)

public lemma phase_point (t : 0 < n) (h : z ∈ phases n) :
    z⁻¹ ∈ fixed 0 n ∧ mulAt 0 (z⁻¹) n = (2:ℂ)^n := by
  have u : (z⁻¹)^(modulus n)=1 := by rw [inv_pow,power_eq t h,inv_one]
  constructor
  · rw [fixed_iff t,zero_orbit,show 2^n=modulus n+1 by
      rw [modulus,Nat.sub_add_cancel (one_le_pow₀ (by decide))],pow_succ,u,one_mul]
  rw [zero_weight,← show modulus n = 2^n-1 from rfl,u,mul_one]
  push_cast
  rfl

public lemma analytic_branch (t : 0 < n) (h : z ∈ phases n) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 = z⁻¹ ∧ ∀ᶠ c in 𝓝 0, b c ∈ fixed c n := by
  have d : (2:ℂ)^n ≠ 1 := by
    have m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) t.ne'
    exact_mod_cast m.ne'
  have q : dz (displacement n) (0,z⁻¹) ≠ 0 := by
    rw [dz_displacement,(phase_point t h).2]
    exact sub_ne_zero.mpr d
  obtain ⟨G,a,e,_,k⟩ := chart_parameter (an_displacement n (0,z⁻¹))
    (sub_eq_zero.mpr ((fixed_iff t).mp (phase_point t h).1)) q
  let b := fun c ↦ (G c).2
  refine ⟨b,analyticAt_snd.comp a,congrArg Prod.snd e,?_⟩
  filter_upwards [k] with c u
  rw [Prod.mk.injEq] at u
  have j : (quad (G c).1)^[n] (b c) = b c := sub_eq_zero.mp u.1
  rw [fixed_iff t]
  rwa [u.2] at j

public lemma one_phase (n : ℕ) (t : 0 < n) : 1 ∈ phases n :=
  (mem_nthRootsFinset (modulus_pos t) _).mpr (one_pow _)

public structure Motion (n : ℕ) where
  pos : 0 < n
  move : ℂ → ℂ → ℂ
  initial : ∀ z ∈ phases n, move z 0 = z⁻¹
  analytic : ∀ z ∈ phases n, AnalyticAt ℂ (move z) 0
  periodic : ∀ z ∈ phases n, ∀ᶠ c in 𝓝 0, move z c ∈ fixed c n
  one : ∀ᶠ c in 𝓝 0, move 1 c ∈ fixed c 1

public theorem has_motion (t : 0 < n) : Nonempty (Motion n) := by
  obtain ⟨g,u,e,h⟩ := analytic_branch one_pos (one_phase 1 one_pos)
  choose! b a d v using (fun z (w : z ∈ phases n) ↦ analytic_branch t w)
  refine ⟨⟨t,fun z ↦ if z = 1 then g else b z,?_,?_,?_,?_⟩⟩
  · intro z r; split_ifs with j
    · rwa [j]
    exact d z r
  · intro z r; split_ifs
    · exact u
    exact a z r
  · intro z r; split_ifs
    · exact h.mono fun _ y ↦ fixed_inclusion one_pos (one_dvd _) t y
    exact v z r
  simp only [ite_true]
  exact h

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
