module

public import MandelbrotArea.RamifiedCrowding
public import MandelbrotArea.GuardedDrop
public import MandelbrotArea.TwinGeometry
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
# A quantitative obstruction along the paired returns at an infinitely renormalizable parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

open Contraction.Carve
variable {κ β η : ℝ}

public lemma clearance (s : Guarded c i κ β) (e : (quad c)^[i+1] z = 0) (l : j < i+1) :
    mass c i κ β * ‖critical i c‖^2 ≤ ‖(quad c)^[j] z‖^2 := by
  have v : (quad c)^[i-j] (quad c ((quad c)^[j] z)) = 0 := by
    rw [← iterate_succ_apply,← iterate_add_apply,show i-j+1+j=i+1 by omega,e]
  by_contra! b
  exact s.disk.avoids _ (Nat.sub_le _ _) _ (mem_ball.mpr (by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]; exact b)) v

public lemma guarded_slow (s : InfiniteReturns c) (t : Guarded c i κ β)
    (v : Paired c i ε K g) (l : twinSize c i (g 0) ≤ A)
    (y : B ≤ mass c i κ β) (b : 0 < B) :
    Slow c (g 0) (i+1) (√A) (√(A/B)) := by
  obtain ⟨a,k,z,_⟩ := size_parts (norm_pos_iff.mpr (s.no_center i)) l
  have p := one_pos.trans_le a
  refine ⟨v.returns,fun j o ↦ ?_,Real.le_sqrt_of_sq_le k⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ b]
  calc
    _ ≤ (A * ‖critical i c‖^2) * B := mul_le_mul_of_nonneg_right z b.le
    _ = A * (B * ‖critical i c‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right y (sq_nonneg _)).trans (clearance t v.returns o)) p.le

public theorem sample_slow (k : 0 < κ) (b : 0 < β) (e : 0 < ε) (a : 0 < η)
    (K : ℝ) : ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
    ∀ {c : ℂ} {i : ℕ} {g}, InfiniteReturns c → Guarded c i κ β → Paired c i ε K g →
      η ≤ ‖dyn c (i+1)‖ → Slow c (g 0) (i+1) A B := by
  let y := κ*η^β
  let l := max 1 (cap ε K η)
  have p : 0 < y := by unfold y; positivity
  have d : 0 < l := one_pos.trans_le (le_max_left _ _)
  refine ⟨√l,max 1 (√(l/y)),by positivity,le_max_left _ _,?_⟩
  intro c i g s t v r
  have u : y ≤ mass c i κ β :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow a.le r b.le) k.le
  obtain ⟨o,w,q⟩ := guarded_slow s t v ((v.growth e a r).trans (le_max_right _ _)) u p
  exact ⟨o,fun _ j ↦ (w _ j).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),q⟩

end
end MandelbrotArea.Periods.Ramified
