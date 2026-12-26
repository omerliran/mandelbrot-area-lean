module

public import MandelbrotArea.AnchoredBandBasic

/-!
# Persistence of a match under an auxiliary projection
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {i : Idx} {x z : ℂ} {n : ℕ}
  {U K : Set ℂ} {P F G : ℂ → ℂ} {R : ℝ}

public theorem Projection.match_open (q₀ : Projection U P) (o : IsOpen U)
    (k : IsOpen K) (c : ContinuousOn F K) (b₀ : ContinuousOn G K)
    (e : MapsTo G K disk) (m : EqOn (P ∘ F) (P ∘ G) K) :
    IsOpen {x ∈ K | F x = G x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, eq⟩
  obtain ⟨W, hg, inj⟩ := q₀.local_inj o (e hx)
  have hf : W ∈ 𝓝 (F x) := by rwa [eq]
  have u := k.mem_nhds hx
  filter_upwards [u, c.continuousAt u hf, b₀.continuousAt u hg] with y hy fy gy
  exact ⟨hy, inj fy gy (m hy)⟩

public theorem AnchoredBand.project (g : AnchoredBand B i x n P R)
    (p₀ : z ∈ band 1) (q₁ : B.strip i z ∈ ball (0:ℂ) R) :
    P (g.Γ z) = B.strip i z := by
  rw [g.lift.proj z p₀, comp_apply, radialCut_fix g.pos (mem_ball_zero_iff.mp q₁).le]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
