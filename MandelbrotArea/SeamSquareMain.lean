module

public import MandelbrotArea.SeamSquareBasic
public import MandelbrotArea.SeamSquarePlane
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Interior neighborhoods at the two seams
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {r : ℝ} {z w : ℂ} {u t : I} {W : I × I → ℂ} {U : Set (I × I)}
  {f : ℂ → ℂ} {S : Set ℂ}

/-- Interior points of the parameter square have neighborhoods on
both sides, even at times where two continuous pieces are joined. -/
public theorem open_image_seam (c : Continuous W) (i : InjOn W seamSquare)
    (a : IsOpen U) (j : U ⊆ seamSquare) : IsOpen (W '' U) := by
  have m : MapsTo seamClip (seamClip ⁻¹' U) seamSquare := fun _ h => j h
  have v : InjOn (W ∘ seamClip) (seamClip ⁻¹' U) :=
    i.comp (seamClip_inj.mono (preimage_mono j)) m
  have q := open_image_plane (a.preimage seamClip_cont)
    (c.comp seamClip_cont).continuousOn v
  rwa [image_comp, seamClip_surj.image_preimage] at q

public theorem seam_neighborhood (c : Continuous W) (i : InjOn W seamSquare)
    (b : u ∈ Ioo (0 : I) 1) (v : t ∈ Ioo (0 : I) 1) :
    W '' seamSquare ∈ 𝓝 (W (u,t)) :=
  (open_image_seam c i seamSquare_open Subset.rfl).mem_nhds ⟨(u,t),⟨b,v⟩,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
