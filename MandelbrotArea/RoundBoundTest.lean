module

public import MandelbrotArea.RoundBoundAnnulus
public import MandelbrotArea.RoundBoundLog
public import MandelbrotArea.RoundBoundLift
public import MandelbrotArea.RoundBoundIncrement
public import MandelbrotArea.RoundBoundCompose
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
# A unit round annulus cannot fit in the low strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}
  {D : Set ℂ}
  {R : ℝ} {J : ℂ → ℂ}

/-- An annulus of unit height cannot fit in a filled collar whose
height is less than its own horizontal period. The two orientations
give a zero lift increment, contrary to the logarithm. -/
public theorem Layout.round_test (S : Layout Idx) (i : Idx) (a : (0:ℂ) ∈ S.island i)
    (d : h ≤ 1/4) (v₀ : h < S.width i) (p : 0 < R)
    (b₀ : ball (0:ℂ) R ⊆ S.pool i h) :
    R < Real.exp (2*π)*Metric.diam (S.island i) := by
  by_contra! t₀
  obtain ⟨g,c₀,e,q₀⟩ := S.low_round i d (roundTurn_inside (S.stripEnd i) a b₀ p t₀)
  have f₀ := e.mono_right (band_thin (d.trans (by norm_num : (1:ℝ)/4 ≤ 1)))
  have f₁ := e.mono_right (band_thin (d.trans (by norm_num : (1:ℝ)/4 ≤ 1/2)))
  have b (z : ℂ) (l : z ∈ band 1) :
      S.strip i (g (z+((1:ℝ):ℂ))) = S.strip i (g z) := by
    rw [q₀ _ ((band_shift _ _ _).mpr l),q₀ _ l,Complex.ofReal_one,roundTurn_step]
  obtain ⟨y,m⟩ := (band_connected one_pos).nonempty
  obtain ⟨j,s⟩ := (S.fibers i (f₁ ((band_shift _ 1 _).mpr m)) (f₁ m)).mp (b y m)
  have l := S.extend_period i one_pos one_pos c₀ f₀ b m s
  have v := l.zero_increment e v₀
  obtain ⟨J,h⟩ := S.round_log i a c₀.continuousOn f₀ q₀
  apply roundTurn_changed p h m
  rw [v,Int.cast_zero,zero_mul,add_zero,Complex.ofReal_one] at s
  exact congrArg J s

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
