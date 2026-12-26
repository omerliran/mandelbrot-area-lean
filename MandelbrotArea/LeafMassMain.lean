module

public import MandelbrotArea.LeafMassJacobian
public import MandelbrotArea.LeafMassPlane
public import MandelbrotArea.LeafMassDerivative
public import MandelbrotArea.LeafMassFubini
public import MandelbrotArea.LeafMassOuter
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
# Transverse mass of leaves with disjoint tested crossings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}

public theorem Passage.leaf_totals (E : Passage S) (p : Integrable V) :
    (∀ᵐ s ∂volume.restrict E.middle, IntegrableOn (leafEnergy V (E.leaf s)) (Ioo (0:ℝ) 1)) ∧
    IntegrableOn (fun s => leafTotal V (E.leaf s)) E.middle ∧
    (∫ s in E.middle, leafTotal V (E.leaf s)) = ∫ y in E.start.chart '' E.rectangle, V y := by
  obtain ⟨a,b⟩ := E.area_pull p
  obtain ⟨c,d⟩ := E.plane_pull a
  obtain ⟨v,i,j⟩ := leaf_fubini (W := fun s => leafEnergy V (E.leaf s)) c
    (fun s _ h => E.leaf_energy s V h)
  exact ⟨v,i,j.trans (d.trans b)⟩

/-- A test on an arbitrary set of transverse coordinates gives a lower
bound on the area cost of the density in this physical rectangle. -/
public theorem Passage.test_mass (E : Passage S) (h : StripCost V r) (p : K ⊆ E.middle)
    (w : ∀ t ∈ K, TestCount V (E.leaf t) n) :
    volume.real K * (n:ℝ)^2 ≤ ∫ y in E.start.chart '' E.rectangle, V y := by
  obtain ⟨v,i,j⟩ := E.leaf_totals h.integrable
  rw [← j]
  exact outer_integral p (by simp [Passage.middle]) i (fun s => leafTotal_nonneg h.nonneg (E.leaf s))
    (v.mono fun s j l => (w s l).lower (E.leaf_reg s) h.nonneg j)

/-- All tested families share the same area cost, counted just once. -/
public theorem Lane.test_mass (S : Layout Idx) [Fintype (Lane S)] (h : StripCost V r)
    (K : Lane S → Set ℝ) (sub : ∀ l, K l ⊆ l.rep.middle)
    (w : ∀ l s, s ∈ K l → TestCount V (l.rep.leaf s) n) :
    (∑ l, volume.real (K l)) * (n:ℝ)^2 ≤ r := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun l _ => l.rep.test_mass h (sub l) (w l)).trans ?_
  rw [← integral_iUnion_fintype (fun i : Lane S => i.rep.image_meas)
    (fun _ _ d => Passage.rectangle_apart (Lane.separate S d))
    (fun _ => h.integrable.integrableOn)]
  exact (setIntegral_le_integral h.integrable (Eventually.of_forall h.nonneg)).trans h.bound

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
