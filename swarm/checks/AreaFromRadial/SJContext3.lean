import SJContext1

namespace MandelbrotArea.Periods
open Filter MeasureTheory
open scoped Topology

def layer (q : ℕ) := test q \ ⋃ i : ℕ, ⋃ _ : i < q, test i

noncomputable def area (q : ℕ) := volume.real (layer q)

noncomputable def piece (q : ℕ) (z : ℂ) := (area q : ℂ) * (2*z^q/(1+z^q))

noncomputable def B (z : ℂ) := ∑' q, piece q z

noncomputable def scaledRadial (w : ℂ) :=
  limUnder (𝓝[<] (1:ℝ)) (fun r ↦ ((1-r:ℝ):ℂ) * B (r*w))

def RadialConvergence : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun q ↦ piece q z) (B z)) ∧
  (∀ w : ℂ, ‖w‖ = 1 → Tendsto (fun r : ℝ ↦ ((1-r:ℝ):ℂ) * B (r*w))
    (𝓝[<] (1:ℝ)) (𝓝 (scaledRadial w)))

end MandelbrotArea.Periods
