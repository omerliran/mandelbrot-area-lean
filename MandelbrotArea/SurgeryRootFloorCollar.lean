module

public import MandelbrotArea.SurgeryRootFloorDropReturn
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
# Earlier iterates throughout a disk with a fixed gap
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

variable {H b α β γ : ℝ}

/-- The radius of the disk in units of r² may be large. The gap
to the earlier preimages only has to be a fixed fraction of r². -/
public structure Collar (c : ℂ) (n : ℕ) (T η r : ℝ) : Prop where
  wide : LastDisk.width ≤ T
  small : η ≤ 1
  gap : 0 < η
  pos : 0 < r
  free : ∀ i < n, ∀ z, (quad c)^[i] z = 0 → (T+8*η)*r^2 ≤ dist z c

namespace Collar
variable (h : Collar c n T η r)
include h

public lemma one : 1 ≤ T := LastDisk.width_one.trans h.wide

public lemma clear : Clear c n r := by
  refine ⟨h.pos,?_⟩
  intro i l z Z
  exact (mul_lt_mul_of_pos_right (show LastDisk.width < T+8*η by
    linarith only [h.wide,h.gap]) (sq_pos_of_pos h.pos)).trans_le (h.free i l z Z)

public lemma strict (l : j < n) (v : dist z c < (T+8*η)*r^2) :
    (quad c)^[j] z ≠ 0 := fun g ↦ v.not_ge (h.free j l _ g)

public lemma lower (s : c ∉ attracting) (l : j < n) (v : dist z c ≤ (T+7*η)*r^2) :
    η/(T+8)*(2*r) ≤ ‖(quad c)^[j] z‖ := by
  have Z : z ∈ Tube c {y | Earlier c n y} (T+8) η (r^2) := by
    refine ⟨v.trans (mul_le_mul_of_nonneg_right (by linarith only [h.small])
      (sq_nonneg _)),?_⟩
    rintro y ⟨i,I,Y⟩
    linarith only [h.free _ I _ Y,v,dist_triangle_left y c z,dist_comm y z]
  exact earlier_lower h.gap (by linarith only [h.one,h.small])
    (sq_pos_of_pos h.pos) Z (by linarith only [h.pos] : 0 < 2*r)
    (fun _ m ↦ by linarith only [h.clear.orbit s m]) l

public lemma core : Core c ((T+8*η)*r^2) ((T+3*η)*r^2) (η*r^2) (2*(T+3*η)/η) := by
  have p := h.gap
  have q := sq_pos_of_pos h.pos
  refine ⟨mul_pos p q,by linarith only [mul_pos p q],le_of_eq ?_⟩
  field_simp

end Collar

end
end MandelbrotArea.Periods.Surgery.RootFloor
