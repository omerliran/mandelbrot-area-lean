module

public import MandelbrotArea.SurgerySeveralBlocks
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
# Normalizing inverse branches between arbitrary orbit points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

variable {P : Coordinates T}


public structure Pull (P : Coordinates T) (c x y : ℂ) (n : ℕ) (R : ℝ)
    (g : ℂ → ℂ) : Prop where
  source : x ∈ T
  target : y ∈ T
  positive : 0 < R
  small : R ≤ 1
  analytic : AnalyticOnNhd ℂ g Renorm.disk
  maps : MapsTo g Renorm.disk Renorm.disk
  center : g 0 = 0
  solves : ∀ z ∈ Renorm.disk,
    (quad c)^[n] (P.chart x (g z)) = P.chart y ((R:ℂ)*z)

public lemma scaled (p : 0 < R) (l : R ≤ 1) (m : z ∈ Renorm.disk) :
    (R:ℂ)*z ∈ Renorm.disk := by
  rw [Renorm.disk,mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m)).trans_le l

public theorem pull (P : Coordinates (quad c '' S))
    (d : QuadraticLike ((quad c)^[q]) S W) (p : 0 < q)
    (e : ∀ j ≤ n, critical (j*q) c ∈ quad c '' S) (l : i ≤ n)
    (r : 0 < R) (k : R ≤ 1)
    (h : ∀ j < n-i, R ≤ P.sep (critical (j*q) c) (critical (n*q) c)) :
    ∃ g, Pull P c (critical (i*q) c) (critical (n*q) c) ((n-i)*q) R g := by
  let F := fun z : ℂ ↦ P.chart (critical (n*q) c) ((R:ℂ)*z)
  have u := e n le_rfl
  have j := e i l
  have a := P.bij _ u
  have s : AnalyticOnNhd ℂ F Renorm.disk := fun _ m ↦
    (a.analytic _ (scaled r k m)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have t : ∀ j < n-i, critical (j*q) c ∉ F '' Renorm.disk := by
    rintro j l ⟨z,b,w⟩
    have v := h j l
    rw [← w,Coordinates.sep,show F z = _ from rfl,P.loc_apply u (scaled r k b),norm_mul,
      Complex.norm_real,Real.norm_of_nonneg r.le] at v
    exact v.not_gt (mul_lt_of_lt_one_right r (mem_ball_zero_iff.mp b))
  have m (j) (w : j ≤ n-i) : (quad c)^[j*q] (critical (i*q) c) ∈ quad c '' S := by
    rw [motion]
    exact e _ (by omega)
  have b : (quad c)^[(n-i)*q] (critical (i*q) c) = F 0 := by
    unfold F
    rw [motion,Nat.add_sub_of_le l,mul_zero,P.center _ u]
  obtain ⟨g,z,v,f,o⟩ := lift_many d p s (fun _ x ↦ a.bij.mapsTo (scaled r k x)) t m b
  refine ⟨P.loc (critical (i*q) c) ∘ g,j,u,r,k,
    fun _ q ↦ (P.loc_analytic j _ (v q)).comp (z _ q),
    fun _ q ↦ P.loc_mem j (v q),by rw [comp_apply,f,P.loc_self j],?_⟩
  intro w t
  rw [comp_apply,P.apply_loc j (v t)]
  exact o w t

end Induced

end
end MandelbrotArea.Periods.Surgery
