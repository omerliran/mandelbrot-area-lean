module

public import MandelbrotArea.ActiveMassCount
public import MandelbrotArea.ActiveMassIntegral
public import MandelbrotArea.ActiveMassSum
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
# From pointwise multiplicity to the common area cost
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R ε : ℝ} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {Γ : ℂ → ℂ} {j : Idx} {ζ : I → ℂ}
  {F₁ : ℂ → ℂ}
  {Φ : ι → ℂ → ℂ} {ρ : ℂ → ℝ} {U₀ : Set ℂ}
  {c : ℕ} {Ω : ι → Set ℂ}
variable [Fintype ι]

/-- Integration of one indicator per active sheet, without imposing
any injectivity on the union of their images in the physical plane. -/
public theorem active_total (k : ∀ j, IsOpen (Ω j)) (o : IsOpen U₀)
    (m₀ : volume U₀ ≠ ⊤) (v₀ : ∀ j, Ω j ⊆ U₀)
    (b₀ : ∀ z ∈ U₀, Fintype.card {j // z ∈ Ω j} ≤ c) :
    (∑ j, volume.real (Ω j)) ≤ (c:ℝ) * volume.real U₀ := by
  obtain ⟨p₀,e⟩ := sheetCount_integral (fun j => (k j).measurableSet)
    (fun j => measure_ne_top_of_subset (v₀ j) m₀)
  have i₀ : Integrable (U₀.indicator (fun _ => (c:ℝ))) :=
    (integrableOn_const m₀).integrable_indicator o.measurableSet
  rw [← e]
  refine (integral_mono p₀ i₀ (sheetCount_le v₀ b₀)).trans ?_
  rw [integral_indicator o.measurableSet,setIntegral_const,smul_eq_mul,mul_comm]

/-- One common test for all active sheets over this label. -/
public theorem AnchoredBand.pay (g : AnchoredBand B i x n P R)
    (l : ∀ j, OverStrip B i x n (Φ j)) (A : Layout Idx) (h : ℕ)
    (m₀ : Disjoint B.region (rawPost x n))
    (p₀ : ∀ F, OverStrip B i x n F → ∀ z ∈ band 1, ∃ j, Φ j z = F z)
    (b₀ : ∀ z ∈ band 1, Fintype.card {j // z ∈ g.active A h (Φ j)} ≤ c) :
    ∃ ρ, StripCost ρ ((c:ℝ)*(2*B.width i)) ∧ g.pays A h ρ := by
  obtain ⟨ρ,a₀,e⟩ := pay_family g A h m₀ l p₀
  refine ⟨ρ,a₀.mono ?_,e⟩
  rw [← (B.window_volume i).2]
  exact active_total (fun j => g.active_open A h (l j).map.reg.continuousOn (l j).over)
    (B.window_open i) (B.window_volume i).1 (fun _ _ r₀ => r₀.1) (fun z v => b₀ z v.1)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
