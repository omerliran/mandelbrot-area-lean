module

public import MandelbrotArea.RadialSumMinimal
public import MandelbrotArea.LauricellaElimination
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
# Algebraicity of each boundary trace and shell after division by π
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Polynomial
open Lauricella (K)

public theorem alg_parameter (h : 0 < p) (v : ‖w‖ = 1) (e : w ∈ K)
    (a : (orbit c z p).1 = z) (b : (orbit c z p).2 = w) : c ∈ K := by
  let t : Lauricella.Base w := ⟨w,X,aeval_X _⟩
  exact Lauricella.specialize_alg e
    (Lauricella.from_orbit h w 1 t (by simp) v a (by change w = 1 * _; rw [one_mul,b]))

public theorem alg_cycle (h : 0 < p) (e : c ∈ K) (a : point c z p = z) : z ∈ K := by
  let t : K := ⟨c,e⟩
  have g (n : ℕ) : aeval z (iteratePoly t n) = point c z n := by
    induction n with
    | zero => rw [iteratePoly,aeval_X]; rfl
    | succ n ih =>
      rw [iteratePoly,map_add,map_pow,ih,aeval_C,point_step,quad]
      rfl
  have u : IsIntegral K z :=
    ⟨periodPoly t p,monic_period t h,by change aeval z (periodPoly t p) = 0; rw [periodPoly,map_sub,aeval_X,g,a,sub_self]⟩
  exact mem_algebraicClosure_iff.mpr (u.isAlgebraic.restrictScalars ℚ)

public lemma two_alg : (2:ℂ) ∈ K := by simp

public theorem alg_orbit (e : c ∈ K) (d : z ∈ K) (n : ℕ) :
    point c z n ∈ K ∧ mulAt c z n ∈ K := by
  induction n with
  | zero => exact ⟨d,K.one_mem⟩
  | succ n ih =>
    rw [point_step,quad,pow_two,mulAt_step]
    exact ⟨K.add_mem (K.mul_mem ih.1 ih.1) e,K.mul_mem (K.mul_mem two_alg ih.1) ih.2⟩

public theorem alg_tangent (e : c ∈ K) (d : z ∈ K) (u : a ∈ K) (v : b ∈ K) (n : ℕ) :
    (tangent c z a b n).1 ∈ K ∧ (tangent c z a b n).2 ∈ K := by
  induction n with
  | zero => exact ⟨v,K.zero_mem⟩
  | succ n ih =>
    have g := alg_orbit e d n
    have r := K.mul_mem two_alg g.1
    exact ⟨K.add_mem (K.mul_mem r ih.1) u,K.add_mem
      (K.mul_mem (K.mul_mem two_alg ih.1) g.2) (K.mul_mem r ih.2)⟩

public theorem alg_rate (e : c ∈ K) (d : z ∈ K) (n : ℕ) : rate c z n ∈ K := by
  have g := (alg_orbit e d n).2
  have u := alg_tangent e d K.one_mem K.zero_mem n
  have v := alg_tangent e d K.zero_mem K.one_mem n
  exact K.div_mem (K.sub_mem K.one_mem g) (K.sub_mem (K.mul_mem u.1 v.2)
    (K.mul_mem (K.sub_mem g K.one_mem) u.2))

public lemma alg_root (a : 0 < q) (h : w ^ q = 1) : w ∈ K := by
  exact mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow a (by rw [h]; exact isIntegral_one))

public theorem alg_trace (e : w ∈ nontrivial q) (a : 0 < p) (b : 0 < q) : trace p w ∈ K := by
  have h := (divisors b e).1
  have t := IsPrimitiveRoot.orderOf w
  have y := marks_finite t h a
  have m := t.norm'_eq_one (by omega)
  have g := alg_root (show 0 < orderOf w by omega) t.pow_eq_one
  rw [trace,finsum_mem_eq_finite_toFinset_sum _ y]
  refine K.div_mem (K.sum_mem ?_) (K.natCast_mem _)
  rintro ⟨c,z⟩ u
  obtain ⟨d,v⟩ := y.mem_toFinset.mp u
  have l : (orbit c z p).1 = z := (state c z p).1.trans d.1
  have r : (orbit c z p).2 = w := v
  have j := alg_parameter a m g l r
  have o := alg_root (w:=conj w) (show 0 < orderOf w by omega)
    (by rw [← map_pow,t.pow_eq_one,map_one])
  have i := alg_parameter a ((Complex.norm_conj _).trans m) o
    ((orbit_conj c z p).1.trans (congrArg _ l))
    ((orbit_conj c z p).2.trans (congrArg _ r))
  exact K.mul_mem (K.mul_mem g (alg_rate j (alg_cycle a j d.1) p)) i

public theorem alg_exits (a : 0 < p) (b : 0 < q) : exits p q ∈ K :=
  K.sum_mem fun _ e ↦ alg_trace (Finset.mem_filter.mp e).1 a b

public theorem alg_outgoing (a : 0 < p) (b : 0 < q) : outgoing p q ∈ K :=
  K.sum_mem fun _ e ↦ alg_trace e a b

public theorem alg_entrances (h : 0 < n) : entrances n ∈ K := by
  have u (p : ℕ) : (p:ℂ)^2 ∈ K := by rw [pow_two]; exact K.mul_mem (K.natCast_mem _) (K.natCast_mem _)
  refine K.div_mem (K.neg_mem (K.sum_mem ?_)) (u _)
  intro p e
  have v := (Nat.mem_divisors.mp e).1
  have a := Nat.pos_of_dvd_of_pos v h
  exact K.mul_mem (u _) (alg_exits a (Nat.div_pos (Nat.le_of_dvd h v) a))

public theorem alg_raw (a : 0 < p) (b : 0 < q) : raw p q ∈ K :=
  K.div_mem (K.add_mem (alg_entrances a) (alg_outgoing a b)) (K.natCast_mem q)

end
end MandelbrotArea.Periods.RadialSum
