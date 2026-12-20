module

public import MandelbrotArea.SurgeryRootFloorBoundedDrops
public import MandelbrotArea.ContactDeep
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
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A proportional drop forced by every deep return
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Renorm.Expansion Renorm.Julia Renorm.Contraction

/-- Depth alone forces a drop. This direction needs no upper
bound on the derivative at any time. -/
public theorem deep_drop (s : c ∉ attracting) (j : 0 < n)
    (v : 1 ≤ K) (h : Contacts.Deep c n (1000*K)) :
    ∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1), K*dist y c < dist z c := by
  have o := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have p := one_pos.trans_le v
  have d := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  let r := K*‖critical n c‖/‖dyn c n‖
  have m : DeepLanding c n r (K*‖critical n c‖) :=
    ⟨by unfold r; positivity,by positivity,div_mul_cancel₀ _ d.ne',
      le_mul_of_one_le_left o.le v,fun i t ↦ by linarith only [h i t]⟩
  have k := m.injective le_rfl
  have w := m.radius
  have b : 0 < 8*r/K := by positivity
  have u : ball c (8*r/K) ⊆ ball c (64*r) := by
    apply ball_subset_ball
    exact (div_le_self (by linarith only [m.radius]) v).trans (by linarith only [m.radius])
  have l : (0:ℂ) ∈ ball ((quad c)^[n] c) ((8*r/K)*‖deriv ((quad c)^[n]) c‖/4) := by
    rw [mem_ball,dist_zero_left,← critical_eq,(state _ _ _).2.deriv]
    change ‖critical n c‖ < (8*r/K)*‖dyn c n‖/4
    unfold r
    field_simp
    linarith only [o]
  obtain ⟨y,t,e⟩ := koebe_quarter' ((iterate_entire c n).mono (subset_univ _)) (k.mono u) l
  refine ⟨y,⟨n,le_rfl,e⟩,?_⟩
  rintro z ⟨i,a,f⟩
  by_contra! g
  have u₀ : z ∈ ball c (64*r) := by
    rw [mem_ball]
    linarith only [g,(lt_div_iff₀' p).mp (mem_ball.mp t),w]
  have Z := k.deriv_ne_zero isOpen_ball u₀ (iterate_entire c n _ (mem_univ _))
  rw [(state _ _ _).2.deriv,Rigidity.precritical_zero (show i < n by omega) f] at Z
  exact Z rfl

end
end MandelbrotArea.Periods.Surgery.RootFloor
