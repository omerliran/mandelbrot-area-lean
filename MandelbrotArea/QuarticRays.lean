module

public import MandelbrotArea.QuarticEndpoint
public import MandelbrotArea.ProductKernels
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Radial majorants for Euler differentiation
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

namespace Euler
public abbrev Indices (D : ℕ) := Fin D → ℕ
public abbrev Point (D : ℕ) := Fin D → ℂ
variable {z : Point D} {i : Fin D} {b c : Indices D → ℂ}

@[expose] public def openDisk (z : Point D) : Prop := ∀ i, ‖z i‖ < 1

@[expose] public def mon (b : Indices D → ℂ) (z : Point D) (x : Indices D) : ℂ :=
  b x * ∏ j, z j ^ (x j)

@[expose] public def series (b : Indices D → ℂ) (z : Point D) := ∑' x, mon b z x

@[expose] public def Good (b : Indices D → ℂ) := ∀ z, openDisk z → Summable (mon b z)

@[expose] public def boost (z : Point D) (i : Fin D) (t : ℂ) (j : Fin D) :=
  z j * (if j=i then t else 1)

public lemma mon_boost (b : Indices D → ℂ) (z : Point D) (i : Fin D) (t : ℂ) (x : Indices D) :
    mon b (boost z i t) x = mon b z x * t^(x i) := by
  simp only [mon,boost,mul_pow,Finset.prod_mul_distrib,mul_assoc]
  simp [ite_pow]

public lemma enlarge (h : openDisk z) (i : Fin D) : ∃ R : ℝ, 1 < R ∧ openDisk (boost z i R) := by
  have e : Continuous (fun a : ℝ ↦ ‖z i‖ * a) := continuous_const.mul continuous_id
  have m : ‖z i‖ * (1:ℝ) < 1 := by simpa using h i
  obtain ⟨R,k,l⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).and
    (e.continuousWithinAt.eventually (gt_mem_nhds m))).exists
  refine ⟨R,k,fun j ↦ ?_⟩
  by_cases g : j=i
  · subst j
    rw [boost,ite_eq_left rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans k)]
    exact l
  simpa [boost,g] using h j

public lemma compare_power {R : ℝ} (h : 1 < R) :
    ∃ B : ℝ, ∀ k : ℕ, (k:ℝ) ≤ B*R^k := by
  have p := zero_lt_one.trans h
  have u : ‖R⁻¹‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos p] using inv_lt_one_of_one_lt₀ h
  have e := summable_pow_mul_geometric_of_norm_lt_one 1 u
  refine ⟨∑' n : ℕ, (n:ℝ)^1*(R⁻¹)^n,fun k ↦ ?_⟩
  have a := e.le_tsum k (fun j _ ↦ by positivity)
  rwa [pow_one,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at a

@[expose] public def weight (i : Fin D) (b : Indices D → ℂ) (x : Indices D) :=
  b x * (x i:ℂ)

public lemma mon_weight (b : Indices D → ℂ) (z : Point D) (i : Fin D) (x : Indices D) :
    mon (weight i b) z x = mon b z x * (x i:ℂ) := by
  unfold mon weight
  ring

public lemma Good.weighted (h : Good b) (i : Fin D) : Good (weight i b) := by
  intro z g
  obtain ⟨R,k,u⟩ := enlarge g i
  obtain ⟨B,w⟩ := compare_power k
  apply ((h _ u).norm.mul_left B).of_norm_bounded
  intro x
  rw [mon_weight,mon_boost,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans k),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (w _) (norm_nonneg _)

end Euler

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
