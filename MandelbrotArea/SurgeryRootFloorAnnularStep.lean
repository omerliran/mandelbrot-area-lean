module

public import MandelbrotArea.SurgeryRootFloorAnnularLift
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
# Continuing across an empty annulus with a gain in derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
variable {q : ℕ} {K : ℝ}

/-- An empty annulus passes to the image after the branch and
one more quadratic iteration. The annular factor is squared. -/
public theorem branch_gap (h : Rescaling.Branch c n q (128*K) d) (s : NoShort c n)
    (a : dist w c = d) (t : 1 ≤ K) (e : q+1+k = n) (u : GapAt c n (128*K) d) :
    GapAt c k (K^2) (dist ((quad c)^[q+1] w) c) := by
  intro i l z Z
  obtain ⟨v,rfl⟩ := Ramified.root c z
  rw [LastDisk.offset,show dist (quad c v) c = ‖v‖^2 from by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow],← mul_pow,← mul_pow]
  by_contra! H
  have p := zero_le_one.trans t
  obtain ⟨x,X,L,R⟩ := branch_lift h s a t
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp H.1)
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp H.2)
  have F : (quad c)^[i+1+q] x = 0 := by
    rw [iterate_add_apply,X,iterate_succ_apply]
    exact Z
  exact (u _ (by omega) _ F).elim L.not_gt R.not_gt

public lemma branch_prefix (h : Rescaling.Branch c n q B d) (a : dist w c = d) (l : i ≤ q) :
    ‖dyn c i‖ ≤ 2*‖deriv ((quad c)^[i]) w‖ := by
  have p := h.positive
  have X : ball w (16*d) ⊆ ball c (B*d) := ball_subset_ball' (by
    linarith only [a,p,mul_le_mul_of_nonneg_right h.large p.le])
  have Z := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    ((h.prefix_injective l).mono X) (z:=c) (by rw [dist_comm,a];linarith only [p])).2
  rwa [(state c c i).2.deriv] at Z

public lemma branch_factor (h : Rescaling.Branch c n q (128*K) d)
    (s : NoShort c n) (a : dist w c = d) (t : 4 ≤ K) :
    4 ≤ 2*‖(quad c)^[q] w‖*‖deriv ((quad c)^[q]) w‖ := by
  have k := mul_le_mul_of_nonneg_right (h.outside a) (norm_nonneg (dyn c q))
  have y := mul_le_mul_of_nonneg_left (h.variation a) (norm_nonneg ((quad c)^[q] w))
  linarith only [k,y,h.gain s,t]

end
end MandelbrotArea.Periods.Surgery.RootFloor
