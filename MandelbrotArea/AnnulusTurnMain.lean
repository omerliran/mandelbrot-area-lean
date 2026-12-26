module

public import MandelbrotArea.AnnulusTurnMove
public import MandelbrotArea.AnnulusTurnAdjust
public import MandelbrotArea.LowCollarPeriod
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
# Width comparison from a single lifted loop
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- A single horizontal period of a holomorphic annulus suffices to
compare the period of the associated hole with the annulus height. -/
public theorem Layout.OneTurn.width (v : S.OneTurn i (lap f s))
    (a : s ∈ Ioo 0 h) (b : AnalyticOnNhd ℂ f (band h))
    (m : MapsTo f (band h) S.region) (p : ∀ z ∈ band h, f (z+1) = f z) :
    h * S.width i ≤ 1 := by
  obtain ⟨L,d,r,o,e⟩ := v
  have t : 0 < h := a.1.trans a.2
  obtain ⟨g,j,k,q,w⟩ := S.lift_strip i (band_open _) (band_simple t) b m
    (hline_in a 0) (r 0) (o 0)
  have v₀ := S.path_unique i (lap_cont j.continuousOn a) d
    (fun u => k (hline_in a u)) r (fun u => (q _ (hline_in a u)).trans (o u).symm) w
  have z (y : ℂ) (l : y ∈ band h) :
      S.strip i (g (y+((1:ℝ):ℂ))) = S.strip i (g y) := by
    rw [q _ ((band_shift _ _ _).mpr l),q _ l,Complex.ofReal_one,p _ l]
  have b₀ : g (hline s 0 + ((1:ℝ):ℂ)) = g (hline s 0) + ((1:ℤ):ℂ)*(S.width i:ℂ) := by
    rw [Complex.ofReal_one,← hline_end,w,Int.cast_one,one_mul]
    exact (v₀ 1).trans e
  have c := S.extend_period i t one_pos j k z (hline_in a 0) b₀
  simpa using c.width t k

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
