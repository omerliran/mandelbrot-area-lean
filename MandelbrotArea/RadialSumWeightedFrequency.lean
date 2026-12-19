module

public import MandelbrotArea.RadialSumWeightedRadial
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
# The power of two in a radial frequency
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
@[expose] public def compatible (χ : ℕ → ℝ) (W : ℂ → ℝ) :=
  ∀ p : ℕ, ∀ z : ℂ, z^p = -1 → W z = χ p

@[expose] public def indexAt (z : ℂ) := padicValNat 2 (orderOf z) - 1

public theorem index_eq (h : z^q = -1) : indexAt z = padicValNat 2 q := by
  have t := Periods.order_pos h
  obtain ⟨l,e⟩ := orderOf_dvd_of_pow_eq_one (show z^(2*q) = 1 by
    rw [mul_comm,pow_mul,h]; norm_num)
  have u : 0 < 2*q := by positivity
  rw [e] at u
  have a := Nat.pos_of_mul_pos_left u
  have b := Nat.pos_of_mul_pos_right u
  have v : ¬2 ∣ l := by
    rintro ⟨k,rfl⟩
    have j : q = orderOf z*k := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (e.trans (by ring))
    rw [j,pow_mul,pow_orderOf_eq_one,one_pow] at h
    norm_num at h
  have J := congrArg (padicValNat 2) e
  rw [padicValNat.mul (by decide) t.ne',padicValNat.self (by decide),padicValNat.mul b.ne' a.ne',
    padicValNat.eq_zero_of_not_dvd v] at J
  rw [indexAt]
  omega

public lemma frequency (t : ℝ) :
    compatible (tune 2 t) (fun z ↦ t ^ indexAt z) := by
  intro p z e
  simp only [index_eq e,tune]

public theorem dyadic (a : 0 ≤ t) (b : t ≤ 1) :
    HasSum (fun z : {z : ℂ | ‖z‖ = 1} ↦ ((t ^ indexAt z.val : ℝ):ℂ) * scaledRadial z.val)
      (-2 * ((3*π/8+amount (tune 2 t) : ℝ):ℂ)) :=
  weighted_radial (W:=fun z ↦ t ^ indexAt z) (allowed Nat.prime_two a b) (frequency t)

public theorem only_dyadic (h : Admissible χ) {W : ℂ → ℝ} (u : compatible χ W)
    (q : ℕ) (v : 0 < q) : χ q = tune 2 (χ 2) q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases d : 2 ∣ q
    · obtain ⟨k,rfl⟩ := d
      have g : 0 < k := by omega
      rw [h.mul _ _ (by decide) g,ih k (by omega) g,tune,tune,
        padicValNat.mul (by decide) g.ne',padicValNat.self (by decide),pow_add,pow_one]
    have o := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp d)
    rw [tune,padicValNat.eq_zero_of_not_dvd d,pow_zero,← u q (-1) o.neg_one_pow,
      u 1 (-1) (pow_one _),h.one]

public theorem compatible_iff (h : Admissible χ) :
    (∃ W : ℂ → ℝ, compatible χ W) ↔ ∀ q : ℕ, 0 < q → χ q = (χ 2)^padicValNat 2 q := by
  constructor
  · rintro ⟨_,u⟩
    exact only_dyadic h u
  intro y
  refine ⟨fun z ↦ (χ 2)^indexAt z,?_⟩
  intro p z e
  exact (frequency (χ 2) p z e).trans (y _ (Periods.order_pos e)).symm

end Weighted

end
end MandelbrotArea.Periods.RadialSum
