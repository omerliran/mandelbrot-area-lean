module

public import MandelbrotArea.SurgeryRayProductCoverage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Nearby centers forced by a small spatial derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Threshold

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}

@[expose] public def Located (x : ℂ) (n : ℕ) : Prop :=
  ∀ y : ℂ, y ∉ attracting → ∃ H : ↑components,
    period H ≤ n ∧ dist y (central H).val ≤ 100000000500 * dist x y

public lemma long (u : ‖z‖ < 1) (q : 457*period G ≤ n*(1-‖z‖)) :
    Located (Dirichlet.g G z) n := by
  intro y t
  obtain ⟨H,v,k⟩ := Double.location (G:=G) t u
  have e := le_of_mul_le_mul_right (k.trans q) (sub_pos.mpr u)
  exact ⟨H,by exact_mod_cast e,v⟩

public lemma deep (v : DeepPoint x i) : Located x (914*i) := by
  obtain ⟨G,z,h,rfl,k,a⟩ := v.chart
  have p : 0 < times i G := by unfold times; exact_mod_cast k
  change 1/(2*times i G) < 1-‖z‖ at a
  rw [div_lt_iff₀ (by positivity)] at a
  have w := mul_le_mul_of_nonneg_right (Approach.period_upper i G) (sub_nonneg.mpr h.le)
  apply long (G:=G) h
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [w,mul_le_mul_of_nonneg_right a.le (Nat.cast_nonneg (α:=ℝ) (period G))]

@[expose] public def fee (n : ℕ) := Real.exp (64*457) * ((n:ℝ)+1)^3

public lemma large (n : ℕ) : 2*((n:ℝ)+1)^3 ≤ fee n := by
  rw [fee]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [Real.add_one_le_exp (64*457)]

public lemma positive (n : ℕ) : 0 < fee n := by unfold fee; positivity

public lemma to_deep (v : fee i * ‖dyn x i‖ < 1) : DeepPoint x i :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (large i) (norm_nonneg _)) v

public theorem locate (v : fee i * ‖dyn x i‖ < 1) : Located x i := by
  obtain ⟨G,z,h,rfl,k,_⟩ := (to_deep v).chart
  have q : period G ≤ i := by
    simpa using (Nat.le_div_iff_mul_le (period_pos G)).mp k
  by_cases b : 1/32 ≤ ‖z‖
  · apply long (G:=G) h
    by_contra! w
    have y : times i G*(1-‖z‖) ≤ 2*1*457 := by
      apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
      linarith only [w,mul_le_mul_of_nonneg_right (Approach.period_upper i G)
        (sub_nonneg.mpr h.le),Nat.cast_nonneg (α:=ℝ) (period G)]
    have f := (rim_exp le_rfl b h y).trans
      (mul_le_mul_of_nonneg_left (cubic_interior G h i) (Real.exp_pos _).le)
    rw [mul_one,← mul_assoc] at f
    exact v.not_ge f
  intro y t
  refine ⟨G,q,?_⟩
  have a := le_of_not_gt fun r ↦ b (center_half t G (z:=z) le_rfl r)
  linarith only [a,dist_nonneg (x:=Dirichlet.g G z) (y:=y)]

end Threshold

end
end MandelbrotArea.Periods.Surgery
