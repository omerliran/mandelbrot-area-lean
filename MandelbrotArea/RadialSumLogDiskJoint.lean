module

public import MandelbrotArea.RadialSumLogDiskFiber
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous limits of the finite parameter polynomials
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
variable {ι : Type*} {l : Filter ι} {I : ι → Finset ℕ} {radii : ι → ℕ → ℝ}

/-- The radii can approach the boundary at different speeds.
The bound on the whole array holds even for the last period admitted. -/
public theorem array (t : Tendsto I l atTop)
    (a : ∀ᶠ x in l, ∀ p ∈ I x, radii x p ∈ Ico 0 1)
    (b : ∀ p, Tendsto (fun x ↦ radii x p) l (𝓝[<] 1)) :
    Tendsto (fun x ↦ ∑ p ∈ I x, slope (change (moving p)) 1 (radii x p)) l
      (𝓝 (volume.real attracting/π)) := by
  let f := fun x p ↦ if p ∈ I x then slope (change (moving p)) 1 (radii x p) else 0
  have h (p : ℕ) : Tendsto (fun x ↦ f x p) l (𝓝 (area p/π)) := by
    refine ((limit_period p).comp (b p)).congr' ?_
    filter_upwards [t.eventually_ge_atTop {p}] with x e
    exact (ite_eq_left (Finset.singleton_subset_iff.mp e)).symm
  have g : ∀ᶠ x in l, ∀ p, ‖f x p‖ ≤ area p/π := by
    filter_upwards [a] with x e p
    dsimp [f]
    split_ifs with y
    · exact bound_period p (e p y).1 (e p y).2
    rw [abs_zero]
    exact (first_moment p).nonneg fun k ↦ mul_nonneg (by positivity) (row_nonneg p k)
  rw [← summed_periods.tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence summed_periods.summable h g).congr fun x ↦ ?_
  rw [tsum_eq_sum (s:=I x) (fun p y ↦ ite_eq_right y)]
  exact Finset.sum_congr rfl fun p e ↦ ite_eq_left e

/-- One trace polynomial per index suffices. No rate of approach
to the unit circle is imposed in relation to the admitted periods. -/
public theorem joint (t : Tendsto I l atTop) {v : ι → ℝ} (b : Tendsto v l (𝓝[<] 1)) :
    Tendsto (fun x ↦ π * slope (change (parameter (I x))) 1 (v x)) l
      (𝓝 (volume.real attracting)) := by
  have e : ∀ᶠ x in l, 0 < v x ∧ v x < 1 := b.eventually (Ioo_mem_nhdsLT zero_lt_one)
  have a := array (radii:=fun x _ ↦ v x) t
    (e.mono fun _ w _ _ ↦ ⟨w.1.le,w.2⟩) (fun _ ↦ b)
  have h := a.const_mul π
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at h
  exact h.congr' (e.mono fun x w ↦ congrArg (π * ·) (finite_slope (I x) w.1.le w.2).symm)

end
end MandelbrotArea.Periods.RadialSum.LogDisk
