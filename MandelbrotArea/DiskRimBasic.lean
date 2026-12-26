module

public import MandelbrotArea.DiskPostMain
public import MandelbrotArea.FiniteExteriorAgree
public import MandelbrotArea.ReturnWidthStage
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
# The retained physical disks and their exterior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}

/-- The portion of the chosen physical family retained at stage j. -/
@[expose] public def keptDisks (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ)
    (D : ℂ → Set ℂ) := ⋃ b ∈ markSet m x P j, D b

public theorem kept_mono (c : Cycles m x P) (r : j ≤ h) (D : ℂ → Set ℂ) :
    keptDisks m x P j D ⊆ keptDisks m x P h D := by
  intro a u
  obtain ⟨b,f,w⟩ := mem_iUnion₂.mp u
  exact mem_iUnion₂.mpr ⟨b,markSet_mono c r f,w⟩

public theorem Layered.kept_preimage (l : Layered m x P ψ φ s G k h D)
    (e : T = quad x ∨ T = P ∘ quad x) (p : j ≤ h) :
    T^[j] ⁻¹' holes m x ψ φ s G k (h-j) = keptDisks m x P j D :=
  l.union_eq e p

public theorem Layered.stage_exterior (l : Layered m x P ψ φ s G k h D)
    (e : T = quad x ∨ T = P ∘ quad x) (p : j ≤ h)
    (g : AtStage B x ψ φ s G k (h-j)) :
    T^[j] ⁻¹' B.region = (keptDisks m x P j D)ᶜ := by
  rw [g.1,preimage_compl,l.kept_preimage e p]

public theorem raw_cont (x : ℂ) (j : ℕ) : Continuous ((quad x)^[j]) :=
  (show Continuous (quad x) by unfold quad; fun_prop).iterate j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
