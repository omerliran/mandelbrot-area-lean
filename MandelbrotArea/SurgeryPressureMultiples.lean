module

public import MandelbrotArea.SurgeryPressureDilution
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
# Earlier centers enter the concentration test with the square of the elapsed periods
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


public lemma earlier_weight (h : period H ≤ n) (t : ℝ) :
    times n H * Strip.weight (central H).val (period H) t ≤
      Strip.weight (central H).val (complete n H) t := by
  have a : 1 ≤ n / period H := Nat.div_pos h (period_pos H)
  have b : period H ≤ complete n H := by
    simpa only [complete,one_mul] using Nat.mul_le_mul_right (period H) a
  have u : Circuit.near (central H).val (period H) t ⊆
      Circuit.near (central H).val (complete n H) t := by
    intro G j
    obtain ⟨v,q⟩ := Circuit.mem_near.mp j
    exact Circuit.mem_near.mpr ⟨v.trans b,q⟩
  rw [Strip.weight,Strip.weight,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg u (fun G _ _ ↦ times_nonneg _ _))
  apply Finset.sum_le_sum
  intro G _
  have r : n / period H * (period H / period G) ≤ complete n H / period G := by
    rw [Nat.le_div_iff_mul_le (period_pos G),mul_assoc,complete]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  unfold times
  exact_mod_cast r

public theorem multiples (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10^34 ≤ times n H →
      ∀ α : ℝ, 10^12 ≤ α → 2*10^20*α ≤ times n H →
      B*(times n H)^2 * Strip.weight (central H).val (period H) (α*Edge.radius H) <
        α*burden c n 1 (2*dist c (central H).val) := by
  filter_upwards [dilution s (show 1 ≤ 10^20*B by linarith only [p]) f]
    with n u H h k α a b
  have r := Edge.pos H
  have j := u H h k (α*Edge.radius H) (mul_le_mul_of_nonneg_right a r.le) (by
    rw [reach]
    linarith only [mul_le_mul_of_nonneg_right b r.le])
  rw [reach] at j
  have m := times_nonneg n H
  have q := one_pos.trans_le p
  have t := mul_le_mul_of_nonneg_left (earlier_weight h.1 (α*Edge.radius H))
    (show 0 ≤ B*times n H*Edge.radius H by positivity)
  apply lt_of_mul_lt_mul_right _ r.le
  linarith only [j,t]

public theorem multiple_coverage (s : c ∉ attracting) (p : 1 ≤ B)
    (w : ∃ᶠ n in atTop, ∃ (H : ↑components) (α : ℝ), Cluster.Nearest c n H ∧
      10^34 ≤ times n H ∧ 10^12 ≤ α ∧ 2*10^20*α ≤ times n H ∧
      α*burden c n 1 (2*dist c (central H).val) ≤
        B*(times n H)^2*Strip.weight (central H).val (period H) (α*Edge.radius H)) :
    Ample c := by
  by_contra f
  obtain ⟨n,⟨H,α,h,k,a,b,v⟩,u⟩ := (w.and_eventually (multiples s p f)).exists
  exact (u H h k α a b).not_ge v

end Pressure

end
end MandelbrotArea.Periods.Surgery
