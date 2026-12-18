module

public import MandelbrotArea.RimReturnMarkGap
public import MandelbrotArea.ReciprocalRound
public import MandelbrotArea.RecordTriangle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The inverse branches along the full marked orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

open ReturnJet.Reciprocal
variable {R : ℝ} {g : ℂ → ℂ}

namespace Protected
variable (h : Protected t q z R g)
include h

/-- The holomorphic inverse of depth i following the same preimage. -/
@[expose] public def inverseAt (t : ℝ) (q : ℕ) (R : ℝ) (g : ℂ → ℂ) (i : ℕ) (u : ℂ) :=
  (quad (t:ℂ))^[q-i-1] (g (R*u))

public lemma origin_at (p : i < q) :
    inverseAt t q R g i 0 = mark q i t := by
  rw [inverseAt,mul_zero,h.origin,identify h.shadow p,
    h.shadow.coe (by omega) (by omega)]

public lemma terminal_at (u : ℂ) (a : u ∈ disk) :
    inverseAt t q R g 0 u = R*u := by
  rw [inverseAt,Nat.sub_zero]
  apply h.chart.inv
  apply mem_ball_zero_iff.mpr
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.chart.pos.le]
  exact mul_lt_of_lt_one_right h.chart.pos (mem_ball_zero_iff.mp a)

omit h in
public lemma follow (t : ℝ) (R : ℝ) (g : ℂ → ℂ) (p : i < q-1) :
    quad (t:ℂ) ∘ inverseAt t q R g (i+1) = inverseAt t q R g i := by
  funext u
  rw [inverseAt,comp_apply,inverseAt,show q-i-1=q-(i+1)-1+1 by omega,iterate_succ_apply']

public theorem sheet (p : i < q) : Sheet (inverseAt t q R g i) := by
  refine ⟨fun u a ↦ (iterate_entire (t:ℂ) (q-i-1) _ (mem_univ _)).comp_of_eq
    (h.normalized.ana _ a) rfl,?_⟩
  intro u a v b e
  have y := congrArg ((quad (t:ℂ))^[i]) e
  rw [inverseAt,inverseAt,← iterate_add_apply,← iterate_add_apply,
    show i+(q-i-1)=q-1 by omega] at y
  change inverseAt t q R g 0 u = inverseAt t q R g 0 v at y
  rw [h.terminal_at u a,h.terminal_at v b] at y
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.chart.pos.ne') y

public theorem derivative (p : i < q) :
    deriv (inverseAt t q R g i) 0 = (R:ℂ)/(D q i t:ℂ) := by
  induction i with
  | zero =>
    have e : inverseAt t q R g 0 =ᶠ[𝓝 0] fun u : ℂ ↦ R*u :=
      mem_of_superset (ball_mem_nhds _ one_pos) h.terminal_at
    rw [e.deriv_eq]
    simp [D]
  | succ i ih =>
    have l : i < q-1 := by omega
    have u := congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (follow t R g l)
    rw [deriv_comp _ (quad_deriv _ _).differentiableAt
      ((h.sheet p).analytic _ Charts.center_mem).differentiableAt,
      (quad_deriv _ _).deriv,h.origin_at p,ih (by omega)] at u
    have a := Complex.ofReal_ne_zero.mpr (mark_ne h.shadow l)
    have b := Complex.ofReal_ne_zero.mpr (D_ne h.shadow (i:=i) (by omega))
    simp only [D,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp at u ⊢
    linear_combination u

end Protected

end Inverse

end
end MandelbrotArea.Rigidity.Segment
