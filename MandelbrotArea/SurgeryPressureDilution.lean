module

public import MandelbrotArea.SurgeryPressureCoverage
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
# Local weighted counts cannot retain a positive share of the full annulus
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


public theorem disk_obstruction (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ (H : ↑components) (R T t : ℝ), TwoScale.Path c n H R T →
      offset H ≤ t → t ≤ reach n H → 2*t ≤ dist c (central H).val →
      t + dist c (central H).val ≤ R →
      B*reach n H*Strip.weight (central H).val (complete n H) t < T^3*burden c n 1 R*t := by
  by_contra! h
  exact f (disk_coverage s p h)

public theorem dilution (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10^34 ≤ times n H →
      ∀ t : ℝ, offset H ≤ t → 2*t ≤ reach n H →
      B*reach n H*Strip.weight (central H).val (complete n H) t <
        burden c n 1 (2*dist c (central H).val)*t := by
  filter_upwards [disk_obstruction s (show 1 ≤ 8*B by linarith only [p]) f]
    with n u H h k t a b
  have j := center_dist_pos s H
  have v : TwoScale.Path c n H (2*dist c (central H).val) 2 :=
    ⟨s,h,k,by positivity,by norm_num,le_rfl,by linarith only⟩
  have q := (offset_pos H).trans_le a
  have g := u H _ _ _ v a (by linarith only [b,q]) (b.trans v.distance)
    (by linarith only [b,q,v.distance])
  linarith only [g]

public theorem half (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10^34 ≤ times n H →
      B*Strip.weight (central H).val (complete n H) (reach n H/2) <
        burden c n 1 (2*dist c (central H).val) := by
  filter_upwards [dilution s p f] with n u H h k
  have y : offset H ≤ reach n H/2 := by
    rw [offset,reach]
    linarith only [Edge.pos H,mul_le_mul_of_nonneg_right k (Edge.pos H).le]
  have a := u H h k _ y (by linarith only)
  have q := (chosen h.1).1
  have j := one_pos.trans_le (Shell.burden_one c n (2*dist c (central H).val) le_rfl)
  apply lt_of_mul_lt_mul_left _ q.le
  linarith only [a,mul_pos j q]

end Pressure

end
end MandelbrotArea.Periods.Surgery
