module

public import MandelbrotArea.SurgeryRootFloorShiftAtoms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Visibility of the concentration point from escaping orbits
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

public lemma orbit_closed_forward (a : x ∈ orbitSet c) (i : ℕ) :
    point c x i ∈ orbitSet c := by
  suffices h : MapsTo (fun z ↦ point c z i) (range (point c 0)) (range (point c 0)) from
    h.closure (cont_point c i) a
  rintro _ ⟨n,rfl⟩
  exact ⟨i+n,iterate_add_apply _ _ _ _⟩

public lemma orbit_closed_bound (s : InfiniteReturns c) (a : x ∈ orbitSet c) :
    ‖x‖ ≤ 2 := by
  have v : range (point c 0) ⊆ {p : ℂ | ‖p‖ ≤ 2} := by
    rintro _ ⟨(_|n),rfl⟩
    · change ‖(0:ℂ)‖ ≤ 2
      norm_num
    change ‖(quad c)^[n+1] 0‖ ≤ 2
    rw [iterate_succ_apply,show quad c 0 = c by simp [quad],← critical_eq]
    exact critical_bound s.exceptional_mem.1 n
  exact closure_minimal v (isClosed_le continuous_norm continuous_const) a

/-- Divergence of the derivatives makes the point visible from the exterior. -/
public lemma heavy_visible (s : InfiniteReturns c) (h : ¬Light c x) :
    x ∈ closure {p | Esc c p} := by
  apply Metric.mem_closure_iff.mpr
  intro R p
  by_contra! l
  obtain ⟨i,t⟩ := ((heavy_summable s h).tendsto_atTop_zero.eventually_lt_const
    (show 0 < R/6 by positivity)).exists
  rw [inv_eq_one_div,div_lt_div_iff₀ (norm_pos_iff.mpr (heavy_regular s h i))
    (by norm_num : (0:ℝ) < 6)] at t
  have diff : Differentiable ℂ ((quad c)^[i]) :=
    (show Differentiable ℂ (quad c) from fun z ↦ (quad_deriv _ z).differentiableAt).iterate i
  have b (y : ℂ) (v : y ∈ sphere x (R/2)) : ‖(quad c)^[i] y‖ ≤ 3 := by
    by_contra! g
    have r := l y (show Esc c y from ⟨i,g.le⟩)
    rw [dist_comm,mem_sphere.mp v] at r
    linarith
  have w := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos p)
    diff.diffContOnCl b
  rw [(state c x i).2.deriv,le_div_iff₀ (half_pos p)] at w
  change ‖mulAt c x i‖ * _ ≤ _ at w
  linarith

end
end MandelbrotArea.Periods.Surgery.RootFloor
