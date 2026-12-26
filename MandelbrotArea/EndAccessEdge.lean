module

public import MandelbrotArea.EndAccessRim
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
# Coverage and analytic extension on any lifted ideal arc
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

namespace Side

public theorem rim_missing (m : z ∈ X.arc) : rimValue S.proj z ∉ S.region := by
  obtain ⟨i,u,d,h⟩ := X.ideal
  rw [h] at m
  obtain ⟨x₀,a,rfl⟩ := m
  rw [d.rim (S.collars.port i) S.cover a]
  exact (S.collars.port i).missing _ (wind_unit a).le

public theorem extension (m : z ∈ X.arc) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧
      f z = rimValue S.proj z ∧ f =ᶠ[𝓝[disk] z] S.proj := by
  obtain ⟨i,u,d,h⟩ := X.ideal
  rw [h] at m
  obtain ⟨x₀,a,rfl⟩ := m
  rw [d.rim (S.collars.port i) S.cover a]
  exact d.extension (S.collars.port i) S.cover a

public theorem rim_reached (m : z ∈ X.arc) :
    Reached S.region (rimValue S.proj) disk z := by
  obtain ⟨i,u,d,h⟩ := X.ideal
  rw [h] at m
  obtain ⟨x₀,a,rfl⟩ := m
  have b := (S.collars.port i).touch_region a
  have l := d.rim (S.collars.port i) S.cover a
  refine ⟨by rw [l]; exact b.limit,?_⟩
  intro N hn
  rw [l]
  refine mem_of_superset (b.covers (u ⁻¹' N) ((d.regular x₀ a).continuousAt hn)) ?_
  rintro _ ⟨v,⟨j,t₀⟩,rfl⟩
  exact ⟨u v,⟨j,d.inside t₀⟩,(S.cover.rim (d.inside t₀)).trans (d.over v t₀)⟩

end Side

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
