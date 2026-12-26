module

public import MandelbrotArea.EndAccessEnds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind

/-!
# Analytic continuation to the nearby rim
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}
  {P C H : ℂ → ℂ} {R ε : ℝ} {Z : Set ℂ} {L₀ R₀ : ℂ}

/-- Agreement on the disk side determines the extension at every
nearby point in the closed disk. -/
public theorem Side.extension_closed (m : z ∈ X.arc) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧
      f =ᶠ[𝓝[closedBall 0 1] z] rimValue S.proj := by
  obtain ⟨f,a,b,-,c⟩ := extension m
  obtain ⟨N,d,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp c
  refine ⟨f,a,b,?_⟩
  filter_upwards [self_mem_nhdsWithin, a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr d).filter_mono nhdsWithin_le_nhds] with y i j t₀
  exact (rim_of_extension i j (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨N,t₀,h⟩)).symm

public theorem Side.onto_closed (X : Side S) (m : z ∈ fullBand) :
    X.lift z ∈ closedBall 0 1 := by
  rcases full_cases m with i|i|i
  · exact ball_subset_closedBall (X.into i)
  · exact X.bound (X.orient.from_axis i)
  obtain ⟨v,-,a⟩ := unfold_lid i
  rw [lift,unchannel,a,mem_closedBall_zero_iff]
  exact (X.orient.source_unit _).le

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
