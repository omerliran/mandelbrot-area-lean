module

public import MandelbrotArea.SatelliteOrderDivides
public import MandelbrotArea.SatelliteOrderPower
public import MandelbrotArea.SatelliteOrderGap
public import MandelbrotArea.SatelliteOrderArm
import all MandelbrotArea.SimpleCocycle
import Ray.Analytic.Analytic
import Mathlib.Topology.Order.LeftRight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A universal separation estimate for every pair of contacting tiles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Julia Envelope Fan
variable {a c x w : ℂ} {d h p q i j r n : ℕ} {W : ℕ → ℂ} {U V K S : Set ℂ}
    {F χ g : ℂ → ℂ} {T : ℝ} {Q : ℕ → ℕ} {Y Z : ℕ → Set ℂ}

/-- The contact period bound comes from a single angle orbit of a
point in the actual small filled set. No parameter copy is needed. -/
public theorem level_radial (s : Level c q U V) (t : InfiniteReturns c)
    (m : x ∈ filled ((quad c)^[q]) U) (p : 0 < d)
    (fix : (quad c)^[d] x = x) :
    (q : ℝ) * Real.log ‖mulAt c x d‖ ≤ 256 * Packing.rate * (d:ℝ)^2 := by
  have rep := Envelope.all_repelling t p fix
  obtain ⟨h,W,ang,lim⟩ := Access.orbit t.exceptional_mem.1 p fix rep
  have b : Packing.State d h W c x := ⟨ang,p,t.exceptional_mem.1,fix,rep,lim⟩
  obtain ⟨fixed,angle⟩ := angle_return b
  exact radial_bound b (level_ray_dvd s t m (Nat.mul_pos p ang.pos)
    fixed (ang.unit 0) (lim 0) angle)

/-- A universal constant limits all contacts at all sufficiently high
levels at each uncovered parameter. The onset may depend on c. -/
public theorem contact_separation :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬ Ample c →
    ∃ N : ℕ, ∀ {q i j : ℕ} {U V : Set ℂ}, N ≤ q → Level c q U V →
    i < j → j < q → ¬ Disjoint (tile c q U i) (tile c q U j) →
    (q:ℝ) ≤ C * (Nat.gcd q (j-i):ℝ)^2 := by
  obtain ⟨R,p,a⟩ := high_contact_gap
  have l := Real.log_pos p
  have r := Packing.rate_pos
  refine ⟨256 * Packing.rate / Real.log R,by positivity,?_⟩
  intro c t bad
  obtain ⟨N,h⟩ := a t bad
  refine ⟨N,?_⟩
  intro q i j U V z s u v b
  obtain ⟨d,x,dp,dq,dj,m,e⟩ := contact_mark s u v b
  have w := Real.log_le_log (zero_lt_one.trans p) (h z s m e dp)
  have dn : (d : ℝ) ≤ (Nat.gcd q (j-i) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ s.pos) (Nat.dvd_gcd dq dj)
  rw [div_mul_eq_mul_div,le_div_iff₀ l]
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg q)).trans
    ((level_radial s t m dp e.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) dn 2)
        (by positivity)))

end
end MandelbrotArea.Periods.Renorm.Coverage
