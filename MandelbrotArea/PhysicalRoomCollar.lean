module

public import MandelbrotArea.PhysicalRoomPacked
public import MandelbrotArea.PhysicalRoomLocal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# A uniform chart radius from a uniform physical gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}

/-- A Euclidean gap along a connected inner set gives a smaller disk
in target coordinates. The bound does not involve the physical scale. -/
public theorem inner_radius (C : ℝ) (p : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ {W V : Set ℂ} {f : ℂ → ℂ} {d : ℝ},
      0 < d → DiskMap f V → IsPreconnected W → f 0 ∈ W →
      W ⊆ V → V ⊆ ball 0 (C*d) →
      (∀ y ∈ W, ball y (α*d) ⊆ V) → W ⊆ f '' ball 0 (r^2) := by
  obtain ⟨δ,u,v,lower⟩ := packed_lower C p
  refine ⟨1-δ/4,by linarith,by linarith,?_⟩
  intro W V f d t h g z s q e
  let F := invFunOn f disk
  let H (z : ℂ) := 1 - ‖F z‖
  have m : MapsTo F V disk := fun _ j => (invFunOn_pos (h.bij.surjOn j)).1
  have c : ContinuousOn H W := continuousOn_const.sub (h.inverse.continuousOn.mono s).norm
  have center : H (f 0) = 1 := by
    simp only [H,F,h.bij.invOn_invFunOn.1 Charts.center_mem,norm_zero,sub_zero]
  have step (z) (a : z ∈ W) (w) (_ : w ∈ W) (l : dist z w < α*d/2) : H z ≤ 6 * H w :=
    local_margin (mul_pos p t) (h.inverse.mono (e z a)) (m.mono_left (e z a)) l
  intro y i
  have bound : δ ≤ 1 - ‖F y‖ := lower t g (s.trans q) c z center step y i
  refine ⟨F y,mem_ball_zero_iff.mpr ?_,h.bij.invOn_invFunOn.2 (s i)⟩
  nlinarith only [bound,u,sq_nonneg δ]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
