module

public import MandelbrotArea.LowCollarOpen
public import MandelbrotArea.LowCollarLift
public import MandelbrotArea.LowCollarLow
public import MandelbrotArea.LowCollarGrow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lifting a map that approaches a physical disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {K U V : Set ℂ} {i j : Idx} {x y z : ℂ}
  {f g : ℂ → ℂ} {r h t p q ε δ : ℝ}

/-- Physical convergence to the disk gives uniform coverage of all
low source points by each prescribed low target strip. -/
public theorem Approaches.into_strip (a : Approaches f (S.island i))
    (u : 0 < h) (m : MapsTo f (band h) S.region) (b : 0 < t) :
    ∃ δ > 0, δ ≤ h ∧ MapsTo f (band δ) (S.strip i '' band t) := by
  obtain ⟨η,e,k⟩ := a _ (S.pool_open i (lt_min b one_pos) (min_le_right _ _))
    subset_union_left
  refine ⟨min η h,lt_min e u,min_le_right _ _,fun z v => ?_⟩
  rcases k (band_thin (min_le_left _ _) v) with x|x
  · exact False.elim (disjoint_left.mp (S.misses i) x (m (band_thin (min_le_right _ _) v)))
  exact image_mono (band_thin (min_le_left _ _)) x

/-- Lift with the sheet chosen by the lower end and prove that it
continues to approach that end uniformly. -/
public theorem Approaches.lift (a : Approaches f (S.island i)) (u : 0 < h)
    (b : AnalyticOnNhd ℂ f (band h)) (m : MapsTo f (band h) S.region) :
    ∃ g, AnalyticOnNhd ℂ g (band h) ∧ MapsTo g (band h) (band 1) ∧
      (∀ z ∈ band h, S.strip i (g z) = f z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo g (band δ) (band ε)) := by
  obtain ⟨δ,d,l,w⟩ := a.into_strip u m (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨x,k⟩ := (band_connected d).nonempty
  obtain ⟨y,j,e⟩ := w k
  have t : band δ ⊆ band h := band_thin l
  have j₀ := band_thin (by norm_num : (1:ℝ)/4 ≤ 1) j
  obtain ⟨g,c,r,o,i₀⟩ := S.lift_strip i (band_open _) (band_simple u) b m (t k) j₀ e
  have v := S.stays_low i (band_connected d).isPreconnected (c.continuousOn.mono t)
    (r.mono_left t) (fun z h₀ => by rw [o _ (t h₀)]; exact w h₀) k (by rwa [i₀])
  refine ⟨g,c,r,o,fun ε p => ?_⟩
  obtain ⟨s,a₀,-,q⟩ := a.into_strip u m (lt_min p (by norm_num : (0:ℝ) < 1/2))
  refine ⟨min s δ,lt_min a₀ d,fun z hz => ?_⟩
  have l₀ := band_thin (min_le_right s δ) hz
  obtain ⟨z₀,b₀,e₀⟩ := q (band_thin (min_le_left _ _) hz)
  have hy := S.same_height i (band_thin (by norm_num : (1:ℝ)/4 ≤ 1/2) (v l₀))
    (band_thin (min_le_right _ _) b₀) ((o _ (t l₀)).trans e₀.symm)
  exact ⟨(v l₀).1,hy.trans_lt (b₀.2.trans_le (min_le_left _ _))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
