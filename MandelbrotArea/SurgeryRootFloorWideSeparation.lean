module

public import MandelbrotArea.SurgeryRootFloorWideProducts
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
# Separating roots of the same depth using earlier clearance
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

/-- If there is a large disk without any earlier preimage, a
bounded terminal derivative prevents a cluster at the smaller
scale. The constants are uniform in the ratio of the radii. -/
public theorem wide_separation :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {c y z : ℂ} {n : ℕ} {r Q : ℝ},
      c ∉ attracting → 0 < r → 1 ≤ Q → Clear c n (Q*r) →
      A*r*‖dyn c n‖ ≤ Q → A*‖dyn c (n+1)‖ ≤ Q →
      (quad c)^[n] y = 0 → (quad c)^[n] z = 0 →
      dist y c ≤ 32*r^2 → z ≠ y → η*r^2 ≤ dist z y := by
  obtain ⟨C,b,G⟩ := wide_speed
  obtain ⟨A,a,H⟩ := LastDisk.exclude
  have v := one_pos.trans_le b
  have o := one_pos.trans_le (rootCost_one LastDisk.size_large)
  let η := (1/(8*C))/rootCost LastDisk.size
  refine ⟨A,η,by linarith only [a],by unfold η;positivity,?_⟩
  intro c y z n r Q s p t P D M F Z E e
  by_contra! f
  have q := sq_pos_of_pos p
  have h : Clear c n r := by
    refine ⟨p,?_⟩
    intro i l x X
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le
      (le_mul_of_one_le_left p.le t) 2) (zero_le_one.trans width_one)).trans_lt (P.free i l x X)
  have I : rootCost LastDisk.size*dist z y < r^2/(8*C) := by
    rw [← lt_div_iff₀' o]
    apply f.trans_le
    unfold η
    exact le_of_eq (by ring)
  have U : r^2/(8*C) ≤ r^2 := div_le_self q.le (by linarith only [b])
  have V (i) (l : i < n) (w) (m : w ∈ ball y (r^2/(8*C))) : (quad c)^[i] w ≠ 0 :=
    h.strict l (by linarith only [dist_triangle w y c,mem_ball.mp m,U,E,q])
  obtain ⟨w,l,W,v',L,T,B⟩ := PeakTube.centered F Z e V LastDisk.size_large I
  obtain ⟨j,m,g⟩ := T.peak
  have X : dist w c ≤ 33*r^2 := by
    linarith only [dist_triangle w y c,mem_ball.mp l,U,E]
  have Y : C < r^2*Rescaling.speed c j w := by
    have J := B j m g
    rw [show 8*(r^2/(8*C))*Rescaling.speed c j w = (r^2*Rescaling.speed c j w)/C by
      field_simp,one_lt_div v] at J
    exact J
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from m)
  apply H s (wide_failure s h a t W X T d.symm g (G s p t P m X Y) _ _)
  · rw [(state c c n).2.deriv]
    exact D
  rw [(state c c n).2.deriv,← critical_eq]
  change A*‖critical n c‖*‖dyn c n‖ ≤ Q
  rw [critical_step] at M
  linarith only [M,t]

end
end MandelbrotArea.Periods.Surgery.RootFloor
