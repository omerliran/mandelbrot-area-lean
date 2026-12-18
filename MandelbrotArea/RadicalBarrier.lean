module

public import MandelbrotArea.RadicalTest
public import MandelbrotArea.RadicalTail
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
# Infinitely many coefficient inequalities forced by the first positive pole
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public lemma product_continuous (σ : ℕ → ℝ) (q : ℕ) : Continuous (product σ q) := by
  refine continuous_finsetProd _ fun i hi ↦ ?_
  clear hi
  have h : Continuous (scaled σ i) := by
    induction i with
    | zero => rw [scaled]; exact continuous_const
    | succ i ih =>
      rw [scaled]
      exact continuous_const.mul
        ((continuous_const.sub continuous_id).add (continuous_id.mul ih)).sqrt
  exact (continuous_const.sub continuous_id).add (continuous_id.mul h)

public lemma vanishes (p : Hit a q) : product (word a q) q (coord a) = 0 := by
  have u := nonpositive p
  have k := p.pos
  refine Finset.prod_eq_zero (i:=q-1) (Finset.mem_range.mpr (by omega)) ?_
  rw [factor_eq (coord_pos u),par_coord u,(center p).2,sub_self,mul_zero]

@[expose] public def difference (r a : ℝ) (q : ℕ) (s : ℝ) :=
  r*(s*invProd (word a q) q s) - invProd (word a q) q s

public lemma diff_analytic (p : Hit a q) (r : ℝ) :
    AnalyticOnNhd ℝ (difference r a q) (Ico 0 (coord a)) := by
  intro s u
  have h : AnalyticAt ℝ (product (word a q) q) s :=
    Finset.analyticAt_fun_prod _ fun _ b ↦ factor_analytic p u (Finset.mem_range.mp b)
  have g := h.inv (product_pos p u).ne'
  exact (analyticAt_const.mul (analyticAt_id.mul g)).sub g

public lemma diff_next (r a : ℝ) (q n : ℕ) :
    jet (difference r a q) (n+1) = 4*r*(entries (letters a q) q n:ℝ) -
      (entries (letters a q) q (n+1):ℝ) := by
  have h := inv_start (word a q) q
  have g : AnalyticAt ℝ (fun s ↦ s*invProd (word a q) q s) 0 := analyticAt_id.mul h
  have f : AnalyticAt ℝ (fun s ↦ r*(s*invProd (word a q) q s)) 0 := analyticAt_const.mul g
  unfold difference
  rw [jet_sub f h,jet_scale g,jet_next h,orbit_jet,orbit_jet]
  ring

public lemma threshold (p : Hit a q) (h : ∀ᶠ n in atTop, 0 ≤ jet (difference r a q) n) :
    β a ≤ r := by
  have x := coord_pos (nonpositive p)
  obtain ⟨b,y⟩ := lower_of_jets x (diff_analytic p r) h
  have d : Continuous (fun s ↦ b*product (word a q) q s) :=
    continuous_const.mul (product_continuous _ _)
  have e : Continuous (fun s ↦ r*s-1) := (continuous_const.mul continuous_id).sub continuous_const
  have j : b*product (word a q) q (coord a) ≤ r*coord a-1 := by
    apply le_of_tendsto_of_tendsto (d.continuousWithinAt (x:=coord a) (s:=Iio (coord a)))
      (e.continuousWithinAt (x:=coord a) (s:=Iio (coord a)))
    filter_upwards [Ico_mem_nhdsLT x] with s hs
    have m := product_pos p hs
    refine (mul_le_mul_of_nonneg_right (y s hs) m.le).trans_eq ?_
    unfold difference invProd
    field_simp
  rw [vanishes p,mul_zero,coord,← div_eq_mul_inv] at j
  simpa using (le_div_iff₀ (beta_pos (nonpositive p))).mp (sub_nonneg.mp j)

public theorem frequently_above (p : Hit a q) (h : r < β a) :
    ∃ᶠ n in atTop, 4*r*(entries (letters a q) q n:ℝ) < (entries (letters a q) q (n+1):ℝ) := by
  by_contra g
  obtain ⟨N,k⟩ := eventually_atTop.1 (not_frequently.mp g)
  apply h.not_ge (threshold p ?_)
  refine eventually_atTop.2 ⟨N+1,fun n hn ↦ ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [diff_next]
    exact sub_nonneg.mpr (le_of_not_gt (k n (by omega)))

end Radical

end
end MandelbrotArea.Rigidity.Segment
