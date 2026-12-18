module

public import MandelbrotArea.DiskJetCoordinate
public import MandelbrotArea.RadicalInteger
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
# Holomorphic reciprocals of the radial derivative products
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

/-- This test permits any finite number of coefficients of the opposite sign. -/
@[expose] public def OneSign (ε : ℕ → ℤ) (n : ℕ) : Prop :=
  (∀ᶠ k in atTop, 0 ≤ entries ε n k) ∨ (∀ᶠ k in atTop, entries ε n k ≤ 0)

public lemma OneSign.real {ε : ℕ → ℤ} (h : OneSign ε n) :
    stablySigned (invProd (realSigns ε) n) := by
  rcases h with h|h
  · left
    filter_upwards [h] with k l
    rw [← entries_jet]
    exact_mod_cast l
  right
  filter_upwards [h] with k l
  rw [← entries_jet]
  exact_mod_cast l

public lemma real_section (v : ∀ t < a, valid σ n t) (d : a ≤ 0) (u : s ∈ Ico 0 (coord a))
    (l : i < n) : 0 < factor σ i s := by
  rcases u.1.eq_or_lt with g|g
  · simp [← g,factor]
  rw [factor_eq g]
  exact mul_pos (sq_pos_of_pos g) (sub_pos.mpr (v _ (before d g u.2) _ l))

public lemma analytic_invProd (v : ∀ t < a, valid σ n t) (d : a ≤ 0) :
    AnalyticOnNhd ℝ (invProd σ n) (Ico 0 (coord a)) := by
  intro s u
  have g (i : ℕ) (l : i < n) : AnalyticAt ℝ (scaled σ i) s := by
    induction i with
    | zero => rw [scaled]; exact analyticAt_const
    | succ i ih =>
      have y : AnalyticAt ℝ (factor σ i) s :=
        (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul (ih (by omega)))
      rw [scaled]
      exact analyticAt_const.mul (sqrt_analytic y (real_section v d u (by omega)))
  have x : AnalyticAt ℝ (product σ n) s := by
    exact Finset.analyticAt_fun_prod _ fun _ b ↦
      (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul (g _ (Finset.mem_range.mp b)))
  have y : 0 < product σ n s := Finset.prod_pos fun _ b ↦
    real_section v d u (Finset.mem_range.mp b)
  exact x.inv y.ne'

public theorem disk_reciprocal (v : ∀ t < a, valid σ n t) (d : a ≤ 0)
    (e : stablySigned (invProd σ n)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | z.re < a} ∧
      ∀ s : ℝ, s < a → G s * ↑(weight σ n s) = 4^n := by
  obtain ⟨F,h,j⟩ := pringsheim (coord_pos d) (analytic_invProd v d) e
  refine ⟨fun z ↦ F (complexCoord z) * (complexCoord z ^ 2)^n,?_,?_⟩
  · intro z b
    have k := complexCoord_analytic (le_trans (show z.re < a from b).le d)
    exact ((h _ (coord_disk d b)).comp k).mul ((k.pow _).pow _)
  intro s b
  have t := b.le.trans d
  have p := coord_pos t
  have g := scaled_weight σ n p
  rw [par_coord t] at g
  have y : 0 < product σ n (coord s) := Finset.prod_pos fun _ l ↦
    real_section v d ⟨p.le,coord_inc b d⟩ (Finset.mem_range.mp l)
  dsimp only
  rw [coord_real t,j _ ⟨p.le,coord_inc b d⟩,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,invProd,mul_assoc,← g,
    mul_comm (4^n:ℝ),inv_mul_cancel_left₀ y.ne']
  norm_num

end Radical

end
end MandelbrotArea.Rigidity.Segment
