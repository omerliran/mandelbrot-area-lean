module

public import MandelbrotArea.RadialSumDivergence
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
# A finite error bound from a continuation width
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Lauricella

public lemma taylor_bound (e : Collar U r) (i : ℕ) :
    ‖taylor (extended U) i‖ ≤ 6 / (1+r)^i := by
  have l : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  rw [taylor,← l.iteratedDeriv_eq i]
  exact e.coefficients i

@[expose] public def charge (x : ℝ) :=
  72*π * (x / (1-x)^2) * (1-x)⁻¹

public lemma charge_bound (e : Collar U r) (h : 0 ≤ s) (l : s < 1+r) :
    budget (extended U) s ≤ charge (s/(1+r)) := by
  let x := s/(1+r)
  have y := e.pos
  have a : 0 ≤ x := by unfold x; positivity
  have b : x < 1 := (div_lt_one (by linarith : 0 < 1+r)).mpr l
  have v := (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg a] :
    ‖x‖ < 1)).mul_left (72 * π)
  have w := hasSum_geometric_of_lt_one a b
  have d := v.mul w (summable_mul_of_summable_norm v.summable.norm w.summable.norm)
  have u := ((pair_weight e.analytic h l).hasSum).mul_left 2
  refine hasSum_le ?_ u d
  intro ij
  obtain ⟨i,j⟩ := ij
  simp only [pair,norm_mul,Complex.norm_conj,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (taylor_bound e i)
      (show 0 ≤ π*i by positivity)) (taylor_bound e j)
      (norm_nonneg _) (by positivity)) (pow_nonneg h (i+j))
  refine (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold x
  rw [pow_add,div_pow,div_pow]
  ring

@[expose] public def shrink (r : ℝ) := 1 + r/2
@[expose] public def loss (r : ℝ) := charge (shrink r / (1+r))

public theorem estimate (e : Collar U r) (h : 0 < q) :
    ‖sample U q - (volume.real U.val:ℂ)‖ * (shrink r)^q ≤ loss r := by
  have a : 1 < shrink r := lt_add_of_pos_right _ (half_pos e.pos)
  have b : shrink r < 1+r := by unfold shrink;linarith [e.pos]
  exact (geometric_sample e a.le b h).trans
    (charge_bound e (zero_le_one.trans a.le) b)

public theorem estimate_shell (e : ∀ U ∈ Collar.block p, Collar U r) (h : 0 < q) :
    ‖shell p q - (area p:ℂ)‖ * (shrink r)^q ≤ (Collar.block p).card * loss r := by
  have k : 0 ≤ (shrink r)^q ∨ Collar.block p = ∅ := by
    rcases (Collar.block p).eq_empty_or_nonempty with t | ⟨U,t⟩
    · exact Or.inr t
    · exact Or.inl (pow_nonneg (by unfold shrink;linarith [(e U t).pos]) _)
  rw [shell,Collar.area_block,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  rcases k with k|k
  · refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) k).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun U t ↦ estimate (e U t) h)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
  · simp [k]

end
end MandelbrotArea.Periods.RadialSum
