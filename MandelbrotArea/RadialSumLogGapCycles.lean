module

public import MandelbrotArea.RadialSumLogGapTrace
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
# Relating the repelling trace to exact-period powers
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

public lemma phase_count (t : 0 < n) : (phases n).card = modulus n := by
  have e := nthRoots_const_sum (modulus_pos t) 1
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,mul_one] at e
  exact_mod_cast e

public lemma fixed_points (c : ℂ) : exactPoints c 1 = fixed c 1 := by
  ext z
  rw [exact_iff one_pos,fixed_iff one_pos,minimalPeriod_eq_one_iff_isFixedPt]
  rfl

public theorem nonfixed_sum (t : 0 < n) (c : ℂ) :
    ∑ z ∈ fixed c n \ fixed c 1, (mulAt c z n)⁻¹ =
      ∑ p ∈ n.divisors.erase 1, exactPower p (n/p) c := by
  have a : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,t.ne'⟩
  have e := decompose_power t c 1
  unfold powerTrace at e
  simp only [pow_one,mul_one] at e
  rw [Finset.sum_sdiff_eq_sub (fixed_inclusion one_pos (one_dvd _) t),e,
    Finset.sum_erase_eq_sub a,Nat.div_one,sub_right_inj,exactPower,fixed_points]
  refine Finset.sum_congr rfl fun z h ↦ ?_
  have y := weight_pow (show point c z 1 = z from (fixed_iff one_pos).mp h) n
  rw [one_mul] at y
  rw [y,inv_pow]

namespace Motion

variable (M : Motion n)

public lemma off_main {z : ℂ} (h : z ∈ phases n) (u : z ≠ 1) :
    ∀ᶠ c in 𝓝 0, M.move z c ∉ fixed c 1 := by
  have d := (M.analytic z h).continuousAt
  have a : ContinuousAt (fun c ↦ (M.move z c)^2 + c - M.move z c) 0 :=
    ((d.pow 2).add continuousAt_id).sub d
  have e : (M.move z 0)^2+0-M.move z 0 ≠ 0 := by
    rw [M.initial z h,add_zero,sq,← mul_sub_one]
    exact mul_ne_zero (inv_ne_zero (phase_ne M.pos h)) (sub_ne_zero.mpr (mt inv_eq_one.mp u))
  filter_upwards [a.eventually_ne e] with c v
  exact fun b ↦ v (sub_eq_zero.mpr ((fixed_iff one_pos).mp b))

public lemma eventually_injective :
    ∀ᶠ c in 𝓝 0, InjOn (fun z ↦ M.move z c) ↑(phases n) := by
  have t : ∀ᶠ c in 𝓝 0, ∀ z ∈ phases n, ∀ w ∈ phases n, M.move z c = M.move w c → z = w := by
    refine (Finset.eventually_all _).mpr fun z h ↦ (Finset.eventually_all _).mpr fun w v ↦ ?_
    by_cases y : z = w
    · exact .of_forall fun _ _ ↦ y
    have d := ((M.analytic z h).continuousAt.sub (M.analytic w v).continuousAt).eventually_ne
      (y:=0) (by rw [Pi.sub_apply,M.initial _ h,M.initial _ v]
                 exact sub_ne_zero.mpr (mt inv_inj.mp y))
    exact d.mono fun _ e b ↦ False.elim (e (sub_eq_zero.mpr b))
  exact t.mono fun _ h _ a _ b ↦ h _ a _ b

public lemma identifies :
    ∀ᶠ c in 𝓝[≠] (0:ℂ),
      ((phases n).erase 1).image (fun z ↦ M.move z c) = fixed c n \ fixed c 1 := by
  have a : ∀ᶠ c in 𝓝 0, ∀ z ∈ (phases n).erase 1,
      M.move z c ∈ fixed c n \ fixed c 1 := by
    apply (Finset.eventually_all _).mpr
    intro z h
    obtain ⟨u,v⟩ := Finset.mem_erase.mp h
    filter_upwards [M.periodic z v,M.off_main v u] with c d e
    exact Finset.mem_sdiff.mpr ⟨d,e⟩
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,
    M.eventually_injective.filter_mono nhdsWithin_le_nhds,eventually_allowed M.pos] with c d j h
  apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr d)
  rw [Finset.card_sdiff_of_subset (fixed_inclusion one_pos (one_dvd n) M.pos),
    Finset.card_image_iff.mpr (j.mono (Finset.erase_subset _ _)),
    Finset.card_erase_of_mem (one_phase _ M.pos),phase_count M.pos,card_regular M.pos (h _ (dvd_refl _)),
    card_regular one_pos (h _ (one_dvd _)),modulus]
  omega

public theorem decomposition : (fun c ↦ M.repelling c - M.reciprocal 1 c) =ᶠ[𝓝[≠] 0]
    fun c ↦ ∑ p ∈ n.divisors.erase 1, exactPower p (n/p) c := by
  filter_upwards [M.identifies,M.eventually_injective.filter_mono nhdsWithin_le_nhds] with c d j
  rw [repelling,← Finset.sum_erase_eq_sub (one_phase _ M.pos),← nonfixed_sum M.pos,← d,
    Finset.sum_image (j.mono (Finset.erase_subset _ _))]
  rfl

end Motion

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
