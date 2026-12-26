module

public import MandelbrotArea.AnchoredBandBasic

/-!
# Restricting strip sheets to a buffered patch and the auxiliary ball
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {i : Idx} {x p : ℂ} {n h : ℕ}
  {U T : Set ℂ} {P F : ℂ → ℂ} {R : ℝ}

public theorem BufferedLane.within
    (d : BufferedLane A B x n (punctured (rawPost x n) R) P h T)
    (k : ContinuousOn F (band 1)) (o : IsOpen (B.testWindow i)) :
    IsOpen {z ∈ B.testWindow i | B.strip i z ∈ ball (0:ℂ) R ∧ F z ∈ d.patch} := by
  have sub : B.testWindow i ⊆ band 1 := fun _ j => j.1
  change IsOpen (B.testWindow i ∩ (B.strip i ⁻¹' ball (0:ℂ) R ∩ F ⁻¹' d.patch))
  rw [← inter_assoc]
  exact (k.mono (inter_subset_left.trans sub)).isOpen_inter_preimage
    (((B.strip_reg i).continuousOn.mono sub).isOpen_inter_preimage o isOpen_ball) d.patch_open

public theorem BufferedLane.project (d : BufferedLane A B x n U P h T)
    (q₀ : p ∈ d.patch) : P (d.G p) = (quad x)^[n] p :=
  d.data.recovers.lift.proj p (d.patch_sub q₀)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
