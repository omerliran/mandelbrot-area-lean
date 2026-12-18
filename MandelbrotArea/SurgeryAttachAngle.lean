module

public import MandelbrotArea.SurgeryApproachDichotomy
public import MandelbrotArea.SatelliteSpeed
public import MandelbrotArea.AllSatellites
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Finding a primitive satellite angle at the required multiplier depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Attach

open Visits Crowd Approach NeutralCycle
open scoped Classical
variable {G H : ↑components} {D δ u T Q : ℝ} {F : ℂ → ℂ}

public lemma direction (h : ‖a‖ = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ Complex.exp (↑t * Complex.I) = a := by
  refine ⟨a.arg + 2*π,by linarith only [Complex.neg_pi_lt_arg a,Real.pi_pos],?_⟩
  have q := Complex.norm_mul_exp_arg_mul_I a
  rw [h,Complex.ofReal_one,one_mul] at q
  push_cast
  rw [add_mul,Complex.exp_add,q,Complex.exp_two_pi_mul_I,mul_one]

public lemma chord (t u : ℝ) :
    dist (Complex.exp (↑u * Complex.I)) (Complex.exp (↑t * Complex.I)) ≤ |u-t| := by
  have e : (u:ℂ)*Complex.I = (t:ℂ)*Complex.I + Complex.I*↑(u-t) := by push_cast; ring
  rw [dist_eq_norm,e,Complex.exp_add,← mul_sub_one,norm_mul,
    Complex.norm_exp_ofReal_mul_I,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

public lemma odd_angle (p : 0 ≤ t) (h : 0 < k) :
    ∃ i : ℕ, Odd i ∧ |2*π*((i:ℝ)/k)-t| ≤ 2*π/k := by
  let j := ⌊t*k/(4*π)⌋₊
  have u : (j:ℝ) ≤ t*k/(4*π) := Nat.floor_le (by positivity)
  have v : t*k/(4*π) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at u
  rw [div_lt_iff₀ (by positivity)] at v
  refine ⟨2*j+1,⟨j,rfl⟩,?_⟩
  push_cast
  have q : 0 < (k:ℝ) := by positivity
  rw [abs_le]
  constructor
  · field_simp
    linarith only [v]
  field_simp
  linarith only [u]

public lemma dyadic (e : ‖a‖ = 1) (m : ℕ) :
    ∃ w : ℂ, IsPrimitiveRoot w (2^m) ∧ dist w a ≤ 2*π/((2:ℕ)^m:ℕ) := by
  obtain ⟨t,p,rfl⟩ := direction e
  obtain ⟨i,h,b⟩ := odd_angle p (pow_pos (by decide : (0:ℕ)<2) m)
  have k := (Nat.coprime_two_right.mpr h).pow_right m
  refine ⟨_,Complex.isPrimitiveRoot_exp_of_coprime i (2^m) (by positivity) k,?_⟩
  have w := (chord t _).trans b
  convert w using 3
  push_cast
  ring

public theorem angle (e : ‖a‖ = 1) (p : 0 < δ) (v : δ ≤ 1) :
    ∃ (k : ℕ) (w : ℂ), IsPrimitiveRoot w k ∧ 1 < k ∧
      8 < δ*k ∧ δ*k ≤ 16 ∧ dist w a ≤ δ := by
  obtain ⟨m,x,y⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ 8/δ by rw [one_le_div p]; linarith only [v])
    (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀ p] at x
  rw [div_lt_iff₀ p] at y
  have h : δ * (2:ℝ)^(m+1) ≤ 16 := by rw [pow_succ]; linarith only [x]
  obtain ⟨w,q,r⟩ := dyadic e (m+1)
  have b : 1 < (2:ℕ)^(m+1) := one_lt_pow₀ (by decide) (by omega)
  refine ⟨_,w,q,b,?_,?_,r.trans ?_⟩
  · push_cast
    linarith only [y]
  · push_cast
    exact h
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [y,Real.pi_lt_four]

public lemma angle_size (v : δ ≤ 1) (g : 8 < δ*k) :
    64 < δ*(k:ℝ)^2 := by
  have x : 8 < (k:ℝ) := lt_of_lt_of_le g (mul_le_of_le_one_left (by positivity) v)
  linarith only [mul_lt_mul_of_pos_left g (by linarith only [x] : 0 < (k:ℝ)),x]

end Attach

end
end MandelbrotArea.Periods.Surgery
