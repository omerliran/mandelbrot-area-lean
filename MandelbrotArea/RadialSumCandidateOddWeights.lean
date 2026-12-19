module

public import MandelbrotArea.RadialSumCandidateBalance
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
# Total contact weight excluding a prime at every order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

/-- Delete all multiples of the prime before the change from angles of
a given order to primitive angles. -/
@[expose] public def factorAt (n p : ℕ) := 1 - 1/(p:ℝ)^n

public lemma without (hp : Nat.Prime p) {A : ℝ} (n : ℕ)
    (h : HasSum (fun q : ℕ ↦ 1/(q:ℝ)^n) A) :
    HasSum (fun q : ℕ ↦ if p ∣ q then 0 else 1/(q:ℝ)^n) (factorAt n p * A) := by
  have a : Injective (fun k : ℕ ↦ p*k) :=
    fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left hp.pos e
  have t : HasSum (fun q : ℕ ↦ if p ∣ q then 1/(q:ℝ)^n else 0)
      (1/(p:ℝ)^n * A) := by
    refine (a.hasSum_iff (f:=fun q : ℕ ↦ if p ∣ q then 1/(q:ℝ)^n else 0) ?_).mp ?_
    · exact fun q e ↦ ite_eq_right (fun d ↦ let ⟨k,l⟩ := d; e ⟨k,l.symm⟩)
    refine (h.mul_left _).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply,dvd_mul_right,ite_true,Nat.cast_mul,mul_pow]
    ring
  rw [factorAt,sub_mul,one_mul]
  refine (h.sub t).congr_fun fun q ↦ ?_
  split <;> simp

@[expose] public def turn (p : ℕ) (w : Turn) :=
  if p ∣ orderOf w.val then 0 else Affine.weight w

private def line (p q : ℕ) (w : Turn) :=
  if p ∣ q then 0 else Affine.charge (fun _ ↦ 1) q w

private lemma col (hp : Nat.Prime p) (w : Turn) :
    HasSum (fun q ↦ line p q w) ((factorAt 4 p*fourth) * turn p w) := by
  let d := orderOf w.val
  have t : 0 < d := zero_lt_one.trans w.property
  have a : Injective (fun n : ℕ ↦ d*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left t e
  have b (q : ℕ) (h : q ∉ range (fun n : ℕ ↦ d*n)) : line p q w = 0 := by
    rcases q.eq_zero_or_pos with rfl|e
    · simp [line]
    have v : w.val ∉ nontrivial q := fun y ↦
      let ⟨k,z⟩ := (power e).mp y |>.2
      h ⟨k,z.symm⟩
    simp [line,Affine.charge,v]
  apply (a.hasSum_iff b).mp
  refine ((without hp 4 fourth_value).mul_right (turn p w)).congr_fun fun k ↦ ?_
  rcases k.eq_zero_or_pos with rfl|e
  · simp [line]
  have v : w.val ∈ nontrivial (d*k) :=
    (power (Nat.mul_pos t e)).mpr ⟨w.property,dvd_mul_right _ _⟩
  simp only [Function.comp_apply,line,Affine.charge,v,ite_true,hp.dvd_mul,turn,Affine.weight,d,
    Nat.cast_mul,mul_pow]
  by_cases s : p ∣ orderOf w.val <;> by_cases u : p ∣ k <;> simp [s,u]

private lemma row (p q : ℕ) :
    HasSum (line p q)
      ((if p ∣ q then 0 else 1/(q:ℝ)^3) - (if p ∣ q then 0 else 1/(q:ℝ)^4)) := by
  by_cases s : p ∣ q
  · simp only [s,ite_true,sub_self]
    exact hasSum_zero.congr_fun fun _ ↦ ite_eq_left s
  have h : 0 < q := Nat.pos_of_ne_zero (fun e ↦ s (e ▸ dvd_zero p))
  have e := sum_turns h (fun _ ↦ 1)
  rw [Finset.sum_const (s:=Finset.range q),Finset.card_range,nsmul_eq_mul,mul_one] at e
  have u : (∑ _w ∈ nontrivial q, (1:ℝ)) = q - 1 := by linarith
  have v : ((∑ _w ∈ nontrivial q, (1:ℝ))/(q:ℝ)^4) =
      1/(q:ℝ)^3 - 1/(q:ℝ)^4 := by rw [u]; field_simp
  simp only [s,ite_false,← v]
  exact (restricted_rows (fun _ ↦ 1) q).congr_fun fun _ ↦ ite_eq_right s

@[expose] public def primeWeight (p : ℕ) :=
  (factorAt 3 p*apery-factorAt 4 p*fourth)/(factorAt 4 p*fourth)

public theorem prime_total (hp : Nat.Prime p) : HasSum (turn p) (primeWeight p) := by
  let G := fun u : ℕ × Turn ↦ line p u.1 u.2
  let A := fun q : ℕ ↦
    (if p ∣ q then 0 else 1/(q:ℝ)^3) - (if p ∣ q then 0 else 1/(q:ℝ)^4)
  have h : HasSum A (factorAt 3 p*apery-factorAt 4 p*fourth) :=
    (without hp 3 third_value).sub (without hp 4 fourth_value)
  have e (q : ℕ) : ∑' w : Turn, G (q,w) = A q := (row p q).tsum_eq
  have b : 0 ≤ G := by
    intro u
    change 0 ≤ line p u.1 u.2
    unfold line Affine.charge
    split <;> positivity
  have s : Summable G := by
    apply (summable_prod_of_nonneg b).mpr
    refine ⟨fun q ↦ (row p q).summable,?_⟩
    simp_rw [e]
    exact h.summable
  have r : HasSum (fun a : Turn × ℕ ↦ G a.swap)
      (factorAt 3 p*apery-factorAt 4 p*fourth) := by
    have l := s.prod_symm.hasSum
    have v : (∑' a : Turn × ℕ, G a.swap) = ∑' a, G a := (Equiv.prodComm _ _).tsum_eq G
    rw [v,s.tsum_prod] at l
    simp_rw [e] at l
    rw [h.tsum_eq] at l
    exact l
  have l := r.prod_fiberwise (g:=fun w ↦ (factorAt 4 p*fourth) * turn p w) (col hp)
  have a : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have t : 0 < factorAt 4 p := sub_pos.mpr
    ((div_lt_iff₀ (by positivity : 0 < (p:ℝ)^4)).mpr (by simpa using one_lt_pow₀ a (by decide : 4 ≠ 0)))
  exact (l.div_const (factorAt 4 p*fourth)).congr_fun fun w ↦
    (mul_div_cancel_left₀ _ (mul_pos t positive).ne').symm

@[expose] public def oddWeight := (14*apery-15*fourth)/(15*fourth)

public theorem odd_total :
    HasSum (fun w : Turn ↦ if Odd (orderOf w.val) then Affine.weight w else 0)
      oddWeight := by
  have e : primeWeight 2 = oddWeight := by
    unfold primeWeight factorAt oddWeight
    push_cast
    have p := Affine.positive
    field_simp
    ring
  rw [← e]
  refine (prime_total Nat.prime_two).congr_fun fun w ↦ ?_
  simp [turn,← even_iff_two_dvd,← Nat.not_even_iff_odd]

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
