module

public import MandelbrotArea.SurgeryShellTest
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
# The derivative record gives a minimum disk size throughout the exposed layer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma burden_one (c : ℂ) (n : ℕ) (R : ℝ) (l : 1 ≤ C) :
    1 ≤ Prefix.burden c n C R := by
  have v := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n:=3)) l)
  have w : 0 ≤ Strip.weight c n R := Finset.sum_nonneg fun G _ ↦ times_nonneg _ _
  unfold Prefix.burden
  linarith only [v,w]

namespace Eligible
variable (u₀ : Eligible c n H d)
include u₀

public lemma data (l : 1 ≤ C) (m : Low c C n) :
    Prefix.Data c n H C (2*d) 4 (Strip.weight c n (2*d)) ∧
    Prefix.cost c n C (2*d) 4 (Strip.weight c n (2*d)) ≤
      10^28*4^3*Prefix.burden c n C (2*d) := by
  obtain ⟨G,v,y⟩ := (Cluster.cutoff n).exists_min_image (fun W ↦ dist c (central W).val)
    ⟨H,Cluster.mem_cutoff.mpr u₀.period_bound⟩
  have h : Cluster.Nearest c n G :=
    ⟨Cluster.mem_cutoff.mp v,fun J a ↦ y J (Cluster.mem_cutoff.mpr a)⟩
  have j : dist c (central G).val ≤ 2*d := by
    linarith only [h.2 _ u₀.period_bound,u₀.positive,u₀.near]
  refine ⟨⟨Strip.local_data u₀.outside h j,l,m,u₀.period_bound,by norm_num,?_⟩,?_⟩
  · linarith only [u₀.positive,u₀.near]
  exact Prefix.cost_le u₀.outside h l (by norm_num)
    (by linarith only [u₀.omitted G h.1]) j

public theorem estimate (l : 1 ≤ C) (m : Low c C n) :
    times n H*d ≤ 10^43*Prefix.burden c n C (2*d)*Edge.radius H := by
  obtain ⟨h,a⟩ := u₀.data l m
  obtain ⟨x,v⟩ := u₀.test
  have j := h.estimate v (by linarith only [u₀.old])
  have p := times_nonneg n H
  have q := u₀.positive
  have w := one_pos.trans_le (burden_one c n (2*d) l)
  have r := Edge.pos H
  linarith only [mul_le_mul_of_nonneg_right j r.le,mul_le_mul_of_nonneg_right a r.le,
    mul_le_mul_of_nonneg_left (Edge.scales H).1 (mul_nonneg p q.le),
    mul_le_mul_of_nonneg_right u₀.closest
      (mul_nonneg (mul_nonneg p r.le) (jac_pos H).le), mul_pos w r]

end Eligible

end Shell

end
end MandelbrotArea.Periods.Surgery
