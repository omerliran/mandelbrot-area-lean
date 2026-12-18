module

public import MandelbrotArea.RadicalPositive
public import MandelbrotArea.RadicalRadicands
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

/-!
# The endpoint-normalized inverse phase
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def weight (σ : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  4^n * ∏ i ∈ Finset.range n, (pull σ i t - t)

@[expose] public def phase (σ : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  weight σ n t * (pull σ n t - t)

public lemma weight_succ (σ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    weight σ (n+1) t = 4 * phase σ n t := by
  rw [weight,phase,weight,Finset.prod_range_succ,pow_succ]
  ring

public lemma weight_pos (h : valid σ n t) : 0 < weight σ n t :=
  mul_pos (by positivity) (Finset.prod_pos fun _ l ↦
    sub_pos.mpr (h _ (Finset.mem_range.mp l)))

public lemma weight_continuous (σ : ℕ → ℝ) (n : ℕ) : Continuous (weight σ n) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    (pull_continuous σ i).sub continuous_id)

public lemma phase_pos (h : valid σ (n+1) t) : 0 < phase σ n t :=
  mul_pos (weight_pos fun i l ↦ h i (by omega)) (sub_pos.mpr (h n (by omega)))

public lemma scaled_weight (σ : ℕ → ℝ) (n : ℕ) (e : 0 < s) :
    4^n * product σ n s = (s^2)^n * weight σ n (par s) := by
  unfold product weight
  simp only [factor_eq e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  ring

public lemma adjusted_eq (h : Hit a (n+1)) (e : t < a) :
    (a-t)/phase (word a (n+1)) n t =
      ((coord t)^2)^n * (1 + coord t / coord a - coord t) *
        adjusted a (n+1) (coord t) / 4^n := by
  have l := nonpositive h
  have k := e.le.trans l
  have b := coord_pos k
  have p := coord_pos l
  have u := scaled_weight (word a (n+1)) (n+1) b
  rw [par_coord k,weight_succ,pow_succ,pow_succ] at u
  have g : a-t = (1-coord t/coord a)*(1+coord t/coord a-coord t)/coord t^2 := by
    have v := par_sub b p
    rwa [par_coord k,par_coord l] at v
  have y := phase_pos (full h e)
  have x := product_pos h ⟨b.le,coord_inc e l⟩
  rw [g,adjusted]
  field_simp
  linear_combination ((coord a-coord t)*(coord a+coord t-coord a*coord t)/4) * u

public theorem compare_phase (h : Hit a (n+1)) (p : positiveJet (adjusted a (n+1)) 0)
    (e : c < t) (g : t < a) :
    (a-c)*phase (word a (n+1)) n t ≤ (a-t)*phase (word a (n+1)) n c := by
  have l := nonpositive h
  have y := coord_pos (g.le.trans l)
  have x := coord_pos ((e.trans g).le.trans l)
  have b := coord_inc e (g.le.trans l)
  have m := coord_inc g l
  have r : coord c ∈ Ico 0 (coord a) := ⟨x.le,b.trans m⟩
  have v := jet_monotone (analytic h) p r ⟨y.le,m⟩ b.le
  have j := (div_le_div_iff₀ (a:=a-c) (c:=a-t) (phase_pos (full h (e.trans g))) (phase_pos (full h g)))
  rw [← j,adjusted_eq h (e.trans g),adjusted_eq h g]
  have d := coord_pos l
  have w : 0 ≤ 1+coord c/coord a-coord c := sub_nonneg.mpr
    ((coord_le ((e.trans g).le.trans l)).trans (le_add_of_nonneg_right (by positivity)))
  have z : 0 ≤ adjusted a (n+1) (coord c) := div_nonneg
    (sub_nonneg.mpr (div_le_one_of_le₀ r.2.le d.le)) (product_pos h r).le
  have i := coord_factor l b
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ x.le b.le _) _)
      i w (by positivity)) v z (mul_nonneg (by positivity) (w.trans i))) (by positivity)

end Radical

end
end MandelbrotArea.Rigidity.Segment
