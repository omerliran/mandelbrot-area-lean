module

public import MandelbrotArea.DistortionCompare
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Geometric growth forced by a shorter return on a parameter circle
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}

open Susceptibility

open MeasureTheory MeromorphicOn Real

variable {N k : ℕ}


@[expose] public def capMean (a : ℂ) (R : ℝ) (n : ℕ) :=
  mean a R (fun x ↦ dyn x n)

public lemma cap_pos : 0 < capMean a R n := mean_pos

public lemma param_iff : x ∈ CenterCount.params n 0 ↔ critical n x = 0 := by
  rw [CenterCount.mem (Nat.zero_le _),CenterCount.at_zero]

public lemma cap_step (a : ℂ) (p : 0 < R) (n : ℕ) :
    capMean a R (n+1) =
      (2 * ∏ z ∈ CenterCount.params n 0, max R (dist a z)) * capMean a R n := by
  classical
  let E := (Finset.range (n+1)).biUnion fun j ↦ CenterCount.params j 0
  obtain ⟨x,t⟩ := Infinite.exists_notMem_finset E
  have s (i) (l : i ≤ n) : critical i x ≠ 0 :=
    fun k ↦ t (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le l), param_iff.mpr k⟩)
  have h (y : ℂ) : AnalyticAt ℂ (fun z ↦ 2*critical n z) y :=
    analyticAt_const.mul ((critical_entire n).analyticAt y)
  have f (y : ℂ) : critical n y = ∏ z ∈ CenterCount.params n 0, (y-z) := by
    simpa only [CenterCount.at_zero,CenterCount.factors] using
      CenterCount.product (Nat.zero_le n) y
  unfold capMean
  simp_rw [dyn_succ]
  rw [mean_mul p h ⟨x,mul_ne_zero two_ne_zero (s _ le_rfl)⟩
    (fun z ↦ dyn_analytic z n) ⟨x,dyn_before_return (fun i l ↦ s i l.le)⟩]
  simp_rw [f]
  rw [mean_factors p _ two_ne_zero,Complex.norm_ofNat]

public theorem cap_formula (a : ℂ) (p : 0 < R) (n : ℕ) :
    capMean a R n = 2^n * ∏ j ∈ Finset.range n,
      ∏ z ∈ CenterCount.params j 0, max R (dist a z) := by
  induction n with
  | zero =>
    change mean a R (fun _ ↦ (1:ℂ)) = _
    simp [mean_const a R _ one_ne_zero]
  | succ n ih =>
    rw [cap_step a p,ih,Finset.prod_range_succ,pow_succ]
    ring

public lemma cap_mono_step (p : 0 < r) (l : r ≤ R) (d : 0 ≤ A)
    (h : A * capMean a r n ≤ capMean a R n) :
    A * capMean a r (n+1) ≤ capMean a R (n+1) := by
  rw [cap_step a p,cap_step a (p.trans_le l),mul_left_comm A]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h
    (mul_nonneg d cap_pos.le) (by positivity)
  exact Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_left p.le)
    (fun _ _ ↦ max_le_max l le_rfl)

public lemma cap_later (p : 0 < r) (l : r ≤ R) (d : 0 ≤ A)
    (h : A * capMean a r n ≤ capMean a R n) (e : n ≤ N) :
    A * capMean a r N ≤ capMean a R N := by
  induction N, e using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact cap_mono_step p l d ih

public lemma cap_hit (p : 0 < r) (l : r ≤ R) (d : 0 ≤ A)
    (h : A * capMean a r n ≤ capMean a R n)
    (v : critical n x = 0) (b : dist a x ≤ r) :
    (R/r)*A * capMean a r (n+1) ≤ capMean a R (n+1) := by
  classical
  let T := (CenterCount.params n 0).erase x
  have c := param_iff.mpr v
  have w (s : ℝ) (t : r ≤ s) : capMean a s (n+1) =
      2 * (s * ∏ z ∈ T, max s (dist a z)) * capMean a s n := by
    rw [cap_step a (p.trans_le t),← Finset.mul_prod_erase _ _ c,max_eq_left (b.trans t)]
  have k : (∏ z ∈ T, max r (dist a z)) ≤ ∏ z ∈ T, max R (dist a z) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_left p.le) (fun _ _ ↦ max_le_max l le_rfl)
  have e := p.trans_le l
  rw [w r le_rfl,w R l]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k e.le) (by norm_num : (0:ℝ) ≤ 2)) h
      (mul_nonneg d cap_pos.le) (by positivity))
  exact le_of_eq (by field_simp)

/-- Each whole traversal of a center on or inside the smaller circle
forces one power of the radius ratio. -/
public theorem cap_circuits (p : 0 < r) (l : r ≤ R) (v : critical i x = 0)
    (b : dist a x ≤ r) (q : (i+1)*k ≤ N) :
    (R/r)^k * capMean a r N ≤ capMean a R N := by
  have e := p.trans_le l
  induction k generalizing N with
  | zero =>
    apply cap_later (n:=0) p l (by positivity) _ (Nat.zero_le _)
    simp [cap_formula _ p,cap_formula _ e]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at q
    refine cap_later p l (by positivity) ?_ q
    rw [pow_succ']
    apply cap_hit p l (by positivity) (ih (by omega)) _ b
    have y : IsPeriodicPt (quad x) (i+1) 0 := (zero_start _ _).trans v
    rw [← zero_start,add_assoc,add_comm _ (i+1),iterate_add_apply]
    rw [(y.mul_const k).eq]
    exact y.eq

end
end MandelbrotArea.Periods.Distortion
