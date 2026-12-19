module

public import MandelbrotArea.RadialSumCandidateOddFamily
public import MandelbrotArea.RadialSumEnergy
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
# Mixed even orders and the first period-doubling branch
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

open scoped Classical

/-- Nontrivial powers of two. -/
@[expose] public def pure (q : ℕ) := ∃ i : ℕ, 2^(i+1)=q

/-- Orders even but not a power of two. -/
@[expose] public def mixed (q : ℕ) := Even q ∧ ¬pure q

@[expose] public def select (P : ℕ → Prop) (w : Turn) :=
  if P (orderOf w.val) then Affine.weight w else 0

private def bin (w : ℂ) :=
  if pure (orderOf w) then 1/(orderOf w:ℝ)^4 else 0

private lemma pure_large (h : pure q) : 1 < q := by
  obtain ⟨i,rfl⟩ := h
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero i)

private lemma bin_fiber (q : ℕ) :
    (∑' w : (orderOf (G:=ℂ) ⁻¹' {q}), bin w) =
    if pure q then (q.totient:ℝ)/(q:ℝ)^4 else 0 := by
  let S := orderOf (G:=ℂ) ⁻¹' {q}
  have e (w : S) : bin w = (if pure q then 1/(q:ℝ)^4 else 0) := by
    rw [bin,show orderOf w.val=q from w.property]
  simp_rw [e]
  split
  next h =>
    have a := zero_lt_one.trans (pure_large h)
    have v : S = ↑(primitiveRoots q ℂ) := by
      ext z
      exact ((mem_primitiveRoots a).trans IsPrimitiveRoot.iff_orderOf).symm
    change (∑' _ : S, 1/(q:ℝ)^4) = _
    rw [v,tsum_fintype,Finset.sum_const,Finset.card_univ]
    simp [(primitive a).card_primitiveRoots,div_eq_mul_inv]
  · simp

public theorem pure_total : HasSum (select pure) (1/14) := by
  let F := fun q : ℕ ↦ if pure q then (q.totient:ℝ)/(q:ℝ)^4 else 0
  let f := fun n : ℕ ↦ 2^(n+1)
  have s : Injective f := fun _ _ h ↦ Nat.succ.inj
    (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) h)
  have g : HasSum F (1/14) := by
    apply (s.hasSum_iff (f:=F) (fun q e ↦ ite_eq_right e)).mp
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
      (by norm_num)).mul_left (1/16)
    rw [show (1:ℝ)/16*(1-1/8)⁻¹ = 1/14 by norm_num] at h
    refine h.congr_fun fun i ↦ ?_
    have e : pure (f i) := ⟨i,rfl⟩
    simp only [Function.comp_apply,F,e,ite_true,f,Nat.totient_prime_pow_succ Nat.prime_two]
    push_cast
    rw [pow_succ (2:ℝ) i,show (1:ℝ)/8 = 1/2^3 by norm_num,div_pow,one_pow,
      show ((2:ℝ)^3)^i=((2:ℝ)^i)^3 by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    field_simp
    ring
  have t : Summable bin := by
    refine Summable.of_nonneg_of_le (fun w ↦ ?_) ?_ all.summable
    · unfold bin
      split <;> positivity
    · intro w
      simp only [atom,one_dvd,ite_true,bin]
      split <;> simp
  have r := t.hasSum.tsum_fiberwise orderOf
  simp_rw [bin_fiber] at r
  have j : ∑' w, bin w = 1/14 := r.unique g
  have v : ∀ w ∉ range (@Subtype.val ℂ Turn), bin w = 0 := by
    intro w h
    exact ite_eq_right (fun p ↦ h ⟨⟨w,pure_large p⟩,rfl⟩)
  rw [← j]
  exact ((Subtype.val_injective.hasSum_iff v).mpr t.hasSum).congr_fun fun _ ↦ rfl

public theorem mixed_total : HasSum (select mixed) (oddWeight/14) := by
  have o : HasSum (select Odd) oddWeight := by
    refine odd_total.congr_fun fun w ↦ ?_
    unfold select
    split <;> simp_all
  have e : Affine.factor - oddWeight - 1/14 = oddWeight/14 := by
    unfold Affine.factor oddWeight
    have t := Affine.positive
    field_simp
    ring
  rw [← e]
  refine ((weights.sub o).sub pure_total).congr_fun fun w ↦ ?_
  have p : pure (orderOf w.val) → Even (orderOf w.val) := by
    rintro ⟨i,h⟩
    rw [← h,pow_succ]
    exact even_iff_two_dvd.mpr (dvd_mul_left _ _)
  by_cases t : pure (orderOf w.val)
  · simp [select,mixed,t,← Nat.not_even_iff_odd,p t]
  by_cases v : Even (orderOf w.val) <;> simp [select,mixed,t,v,← Nat.not_even_iff_odd]

@[expose] public def core (U : ↑components) (w : Turn) :=
  if mixed (orderOf w.val) then linearArea (Affine.target (U,w)) 1 else 0

public theorem core_total (h : period U = 2) :
    HasSum (core U) (oddWeight/14*(π/16)) := by
  refine (mixed_total.mul_right _).congr_fun fun w ↦ ?_
  have d : HasDerivAt (fun z : ℂ ↦ -1+z/4) (1/4) w.val := by
    refine ((hasDerivAt_const _ (-1:ℂ)).add ((hasDerivAt_id' w.val).div_const 4)).congr_deriv ?_
    ring
  unfold core select
  split
  · rw [transport,linearArea,(period_two h (unit_norm w)).deriv_eq,d.deriv]
    congr 1
    norm_num
    ring
  · rw [zero_mul]

/-- Start with the actual tangent disk at the mixed-even satellite and
apply the exact affine period-doubling weight `i` further times. -/
@[expose] public def repeated (U : ↑components) (p : ℕ × Turn) :=
  (1/16:ℝ)^p.1 * core U p.2

public theorem repeated_total (h : period U = 2) :
    HasSum (repeated U) (-oddTarget/2) := by
  have r := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  have t := core_total h
  have b : 0 ≤ core U := by
    intro w
    unfold core linearArea
    split <;> positivity
  have e : -oddTarget/2 = (1-1/16)⁻¹ * (oddWeight/14*(π/16)) := by
    unfold oddTarget
    ring
  rw [e]
  exact r.mul t (r.summable.mul_of_nonneg t.summable (fun _ ↦ by positivity) b)

public theorem repeated_iff (h : period U = 2) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
      (∑' V, Affine.correction V) + 2*(∑' p, repeated U p) = 0 := by
  rw [criterion,Affine.correction_total.summable.hasSum_iff,(repeated_total h).tsum_eq]
  constructor <;> intro e <;> linarith

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
