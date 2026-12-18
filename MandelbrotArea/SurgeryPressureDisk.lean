module

public import MandelbrotArea.SurgeryPressureEstimate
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
# Linear local density at every sufficiently old nearest center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public lemma disk_sum (w : t + dist c (central H).val ≤ R) :
    Strip.weight (central H).val (complete n H) t ≤
      4 * (strength c n H R t + times n H) := by
  let I := Circuit.near c n R
  let J := Circuit.near (central H).val (complete n H) t
  have h : H ∈ J := by
    apply Circuit.mem_near.mpr
    refine ⟨?_,by rw [dist_self]; exact U₀.positive.le⟩
    have a : 1 ≤ n / period H := Nat.div_pos U₀.path.nearest.1 (period_pos H)
    simpa only [complete,one_mul] using Nat.mul_le_mul_right (period H) a
  have l : J.erase H ⊆ I.erase H := by
    apply Finset.erase_subset_erase
    intro G a
    obtain ⟨j,k⟩ := Circuit.mem_near.mp a
    exact Circuit.mem_near.mpr ⟨j.trans (complete_le _ _),by
      linarith only [w,k,dist_triangle c (central H).val (central G).val]⟩
  have v (G : ↑components) (a : G ∈ I.erase H) :
      0 ≤ times (complete n H) G * (kernel c H G t/2) := by
    have y := U₀.path.nearest.2 G (Circuit.mem_near.mp (Finset.mem_of_mem_erase a)).1
    exact mul_nonneg (times_nonneg _ _)
      (div_nonneg (kernel_nonneg U₀.positive y) (by norm_num))
  have f : (∑ G ∈ J.erase H, times (complete n H) G) ≤ 4 * strength c n H R t := by
    unfold strength
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg l (fun G a _ ↦ v G a)) (by norm_num))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro G a
    have y := U₀.path.nearest.2 G (Circuit.mem_near.mp (Finset.mem_of_mem_erase (l a))).1
    have j := kernel_lb U₀.positive y (Circuit.mem_near.mp (Finset.mem_of_mem_erase a)).2
    linarith only [mul_le_mul_of_nonneg_left j (times_nonneg (complete n H) G)]
  change (∑ G ∈ J, times (complete n H) G) ≤ _
  rw [← Finset.sum_erase_add _ _ h]
  linarith only [f,times_mono (complete_le n H) H,times_nonneg n H]

public theorem disk (w : t + dist c (central H).val ≤ R) :
    Strip.weight (central H).val (complete n H) t * dist c (central H).val ≤
      4*10^30*T^3*toll c n H R*t := by
  linarith only [U₀.estimate,mul_le_mul_of_nonneg_right (U₀.disk_sum w) U₀.distance.le]

public theorem disk_at_record (w : t + dist c (central H).val ≤ R)
    (l : 1 ≤ C) (m : Low c C n) :
    Strip.weight (central H).val (complete n H) t * dist c (central H).val ≤
      4*10^29*T^3*burden c n C R*t := by
  linarith only [U₀.record l m,mul_le_mul_of_nonneg_right (U₀.disk_sum w) U₀.distance.le]

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery
