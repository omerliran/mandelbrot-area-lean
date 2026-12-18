module

public import MandelbrotArea.RadialSumLogPsi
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
# Binary rotations rule out resonances below the period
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

@[expose] public def modulus (n : ℕ) := 2^n-1

public lemma modulus_pos (t : 0 < n) : 0 < modulus n :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) t.ne')

public lemma full_binary (n : ℕ) : ∑ i ∈ Finset.range n, 2^i = modulus n := by
  unfold modulus
  have a : (∑ i ∈ Finset.range n, (2:ℕ)^i)+1 = 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega
  omega

public lemma rotate (i n : ℕ) :
    2^(i%n) ≡ 2^i [MOD modulus n] := by
  have b : 1 ≡ 2^n [MOD modulus n] :=
    (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide) : 1 ≤ (2:ℕ)^n)).mpr (dvd_refl _)
  calc
    _ ≡ 2^(i%n)*(2^n)^(i/n) [MOD modulus n] := by
      simpa using (Nat.ModEq.refl (2^(i%n))).mul (b.pow (i/n))
    _ = 2^i := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

public lemma turn_total (_t : 0 < n) (a : ℕ) :
    ∑ i ∈ Finset.range n, 2^((i+a)%n) = modulus n := by
  induction a with
  | zero =>
    rw [← full_binary]
    exact Finset.sum_congr rfl fun _ h ↦ by rw [Nat.add_zero,Nat.mod_eq_of_lt (Finset.mem_range.mp h)]
  | succ a ih =>
    have b := Finset.sum_range_succ' (fun i ↦ (2:ℕ)^((i+a)%n)) n
    rw [Finset.sum_range_succ,ih,Nat.add_mod_left,zero_add,add_left_inj] at b
    refine Eq.trans (Finset.sum_congr rfl ?_) b.symm
    intro i _
    rw [show i+(a+1)=i+1+a by omega]

@[expose] public def bits (L : List ℕ) := (L.map (fun i ↦ 2^i)).sum

@[expose] public def rotated (n i : ℕ) (L : List ℕ) :=
  (L.map (fun a ↦ 2^((i+a)%n))).sum

public lemma rotated_eq (n i : ℕ) (L : List ℕ) :
    rotated n i L ≡ 2^i * bits L [MOD modulus n] := by
  induction L with
  | nil => simp [bits,rotated,Nat.ModEq]
  | cons a L ih =>
    rw [show rotated n i (a::L) = 2^((i+a)%n)+rotated n i L by simp [rotated],
      show bits (a::L) = 2^a+bits L by simp [bits],mul_add,← pow_add]
    exact (rotate _ _).add ih

public lemma rotations (t : 0 < n) (L : List ℕ) :
    ∑ i ∈ Finset.range n, rotated n i L = L.length * modulus n := by
  induction L with
  | nil => simp [rotated]
  | cons a L ih =>
    have e (i : ℕ) : rotated n i (a::L) = 2^((i+a)%n) + rotated n i L := by simp [rotated]
    simp only [e,Finset.sum_add_distrib,turn_total t,ih,List.length_cons,Nat.succ_mul]
    omega

public theorem gap {L : List ℕ} (u : 0 < L.length) (b : L.length < n) :
    ¬ modulus n ∣ bits L := by
  intro h
  have t := u.trans b
  have d (i : ℕ) : modulus n ≤ rotated n i L := by
    have y := (rotated_eq n i L).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h (2^i)))
    have p : 0 < rotated n i L := by
      cases L with
      | nil => simp at u
      | cons a L => unfold rotated; simp only [List.map_cons,List.sum_cons]; positivity
    exact Nat.le_of_dvd p (Nat.modEq_zero_iff_dvd.mp y)
  have e := Finset.sum_le_sum (s:=Finset.range n) (fun i _ ↦ d i)
  rw [rotations t,Finset.sum_const,Finset.card_range,smul_eq_mul] at e
  exact (Nat.mul_lt_mul_of_pos_right b (modulus_pos t)).not_ge e

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
