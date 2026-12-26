module

public import MandelbrotArea.AnnulusTurnWeak
public import MandelbrotArea.OmittedGrowth
public import MandelbrotArea.SimpleSeparate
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
# Physical levels of a periodic strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- An end represented by a periodic strip of height one, embedded
modulo its period on the lower half. -/
public structure StripEnd (f : ℂ → ℂ) (K : Set ℂ) (p : ℝ) : Prop where
  chart : ∃ C, ClosedChart C K
  pos : 0 < p
  reg : AnalyticOnNhd ℂ f (band 1)
  nz : ∀ z ∈ band 1, deriv f z ≠ 0
  misses : ∀ z ∈ band 1, f z ∉ K
  step : ∀ z ∈ band 1, f (z+p) = f z
  low : Approaches f K
  fibers : ∀ {x y}, x ∈ band (1/2) → y ∈ band (1/2) →
    (f x = f y ↔ ∃ n : ℤ, x = y + (n:ℂ)*(p:ℂ))

@[expose] public def filledStrip (f : ℂ → ℂ) (K : Set ℂ) (t : ℝ) :=
  K ∪ f '' band t

@[expose] public def stripLevel (f : ℂ → ℂ) (t : ℝ) : Set ℂ :=
  range (fun u : ℝ => f (hline t u))

public theorem Layout.stripEnd (S : Layout Idx) (i : Idx) :
    StripEnd (S.strip i) (S.island i) (S.width i) :=
  ⟨⟨_,S.closedChart i⟩,S.width_pos i,S.strip_reg i,
    fun _ h => (S.turn i).ordered.project_simple S.cover S.domain h,
    fun _ h => disjoint_left.mp (S.misses i).symm (S.strip_in i h),
    fun _ h => (S.turn i).project_step S.cover h,S.approaches i,
    fun a b => S.fibers i a b⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
