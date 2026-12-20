module

public import MandelbrotArea.SurgeryRootFloorCollarSeparation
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
# A bound for the number of terminal roots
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

/-- A uniform local bound for the number of terminal roots
throughout the disk, allowing a further margin of size η r². -/
public theorem collar_guard (t : LastDisk.width ≤ T) (p : 0 < η) (k : 1 ≤ K) :
    ∃ N : ℕ, ∀ {c : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Collar c n T η r →
      r*‖dyn c n‖ ≤ K → ‖dyn c (n+1)‖ ≤ K →
      ∀ w, dist w c ≤ T*r^2 → Punctures.Guard c n (η*r^2) N w := by
  obtain ⟨δ,e,L₀⟩ := collar_separation t p k
  obtain ⟨N,G⟩ := Contacts.capacity (T+2*η) e
  refine ⟨N,?_⟩
  intro c n r s h D U w W
  have q := sq_pos_of_pos h.pos
  let S := {z | z ∈ ball c ((T+2*η)*r^2) ∧ (quad c)^[n] z = 0}
  have f : S.Finite := (zeros_finite c n).subset (fun _ t ↦ ⟨n,le_rfl,t.2⟩)
  let I := f.toFinset
  have V (z : I) : z.val ∈ S := f.mem_toFinset.mp z.property
  have b := G (fun i : I ↦ i.val) (a:=c) q
    (fun i ↦ (mem_ball.mp (V i).1).le)
    (fun i j l ↦ L₀ s h D U (V j).2 (V i).2 (mem_ball.mp (V j).1).le
      (fun t ↦ l (Subtype.ext t)))
  refine ⟨?_,I,by simpa only [Fintype.card_coe] using b,?_⟩
  · intro i l z m
    exact h.strict l (by linarith only [dist_triangle z w c,mem_ball.mp m,W,mul_pos p q])
  intro z m a
  exact f.mem_toFinset.mpr ⟨mem_ball.mpr
    (by linarith only [dist_triangle z w c,mem_ball.mp m,W,mul_pos p q]),a⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
