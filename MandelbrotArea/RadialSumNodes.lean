module

public import MandelbrotArea.RadialSumResultant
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
# Distinct zeros and the interior cyclic meshes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

open Polynomial

@[expose] public def shellRadius (k : ℕ) (x : ℝ) := Real.exp (-x / k)

public lemma radius_pos (k : ℕ) (x : ℝ) : 0 < shellRadius k x := Real.exp_pos _

public lemma radius_lt (b : 0 < k) (v : 0 < x) : shellRadius k x < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr v) (by positivity))

public lemma scale (h : 0 < k) (v : 1 < d) (u : ℂ) :
    (d:ℂ) * ((shellRadius k (Real.log d):ℂ) * u)^k = u^k := by
  have b : shellRadius k (Real.log d)^k = (d:ℝ)⁻¹ := by
    rw [shellRadius,← Real.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast h.ne'),
      Real.exp_neg,Real.exp_log (by positivity)]
  rw [mul_pow,← Complex.ofReal_pow,b,Complex.ofReal_inv,Complex.ofReal_natCast,
    ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (Nat.zero_lt_of_lt v).ne'),one_mul]

public lemma times (h : 0 < m) (e : U ∈ families m) : 0 < m / period U :=
  Nat.div_pos (Nat.le_of_dvd h ((families_iff h).mp e)) (period_pos _)

public abbrev Node := Σ _ : ↑components, ℂ

@[expose] public def nodes (m : ℕ) :=
  (families m).sigma fun U ↦ nthRootsFinset (m / period U * m) (1:ℂ)

@[expose] public def draw (m d : ℕ) (y : Node) :=
  extended y.1 ((shellRadius (m / period y.1) (Real.log d):ℂ) * y.2)

public lemma node_iff (h : 0 < m) : (⟨U,w⟩ : Node) ∈ nodes m ↔
    U ∈ families m ∧ w ^ (m / period U * m) = 1 := by
  rw [nodes,Finset.mem_sigma]
  exact and_congr_right fun u ↦ mem_nthRootsFinset (Nat.mul_pos (times h u) h) _

public lemma short (h : 0 < m) (v : 1 < d) (e : (⟨U,w⟩ : Node) ∈ nodes m) :
    ‖(shellRadius (m / period U) (Real.log d):ℂ) * w‖ < 1 := by
  obtain ⟨u,i⟩ := (node_iff h).mp e
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (radius_pos _ _).le,
    root_norm (Nat.mul_pos (times h u) h) _ i,mul_one]
  exact radius_lt (times h u) (Real.log_pos (by exact_mod_cast v))

public lemma drawn (h : 0 < m) (v : 1 < d) {y : Node} (e : y ∈ nodes m) :
    draw m d y ∈ places m d := by
  rcases y with ⟨U,w⟩
  obtain ⟨u,i⟩ := (node_iff h).mp e
  apply place h v u (short h v e)
  rw [scale (times h u) v,← pow_mul,i]

public lemma drawn_inj (h : 0 < m) (v : 1 < d) :
    InjOn (draw m d) ↑(nodes m) := by
  rintro ⟨U,w⟩ u ⟨V,z⟩ y g
  obtain ⟨rfl,i⟩ := univocal (short h v u) (short h v y) g
  have a : w = z := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (radius_pos _ _).ne') i
  rw [a]

public theorem drawn_onto (h : 0 < m) (v : 1 < d) (e : c ∈ places m d) :
    ∃ y ∈ nodes m, draw m d y = c := by
  obtain ⟨U,u,w,_,j,r⟩ := placed h v e
  let t := (shellRadius (m / period U) (Real.log d):ℂ)
  let z := w / t
  have b : t*z = w := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (radius_pos _ _).ne')
  refine ⟨⟨U,z⟩,(node_iff h).mpr ⟨u,?_⟩,?_⟩
  · rw [pow_mul,← scale (times h u) v z]
    change ((d:ℂ) * (t*z)^_)^_ = 1
    rw [b,r]
  · change extended U (t*z) = c
    rw [b,j]

/-- Mean squared size, counting distinct zeros and normalizing by m. -/
@[expose] public def scatter (m d : ℕ) := (∑ c ∈ places m d, ‖c‖^2) / (m:ℝ)

@[expose] public def patch (U : ↑components) (k m : ℕ) (x : ℝ) :=
  (k:ℂ) * average (k*m) (fun u ↦
    let c := extended U ((shellRadius k x:ℂ)*u)
    c * conj c)

public theorem scatter_eq (h : 0 < m) (v : 1 < d) :
    (scatter m d:ℂ) =
      ∑ U ∈ families m, patch U (m / period U) m (Real.log d) := by
  have t : (∑ y ∈ nodes m, ‖draw m d y‖^2) = ∑ c ∈ places m d, ‖c‖^2 :=
    Finset.sum_bij (fun y _ ↦ draw m d y) (fun _ e ↦ drawn h v e)
      (fun _ e _ t g ↦ drawn_inj h v e t g) (fun _ e ↦ by obtain ⟨y,a,b⟩ := drawn_onto h v e; exact ⟨y,a,b⟩) (fun _ _ ↦ rfl)
  rw [scatter,← t,nodes,Finset.sum_sigma,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro U e
  have k := times h e
  have i : (↑(m / period U):ℂ) ≠ 0 := by exact_mod_cast k.ne'
  rw [patch,roots (Nat.mul_pos k h),Nat.cast_mul,← mul_div_assoc,mul_div_mul_left _ _ i,
    Complex.ofReal_sum]
  refine congrArg (· / (m:ℂ)) (Finset.sum_congr rfl ?_)
  intro y _
  rw [draw,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
