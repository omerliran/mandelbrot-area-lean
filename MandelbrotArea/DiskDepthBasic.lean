module

public import MandelbrotArea.DiskLayerMain
public import MandelbrotArea.TipCountMain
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
# One marked family for all earlier stages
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

/-- Index the marks by the iterate of the pushed map. -/
@[expose] public def markSet (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (h : ℕ) : Set ℂ :=
  (P ∘ quad x)^[h] ⁻¹' labels m x

public theorem markSet_succ (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (h : ℕ) :
    markSet m x P (h+1) = (P ∘ quad x) ⁻¹' markSet m x P h := by
  ext a
  simp only [markSet,mem_preimage,iterate_succ_apply]

public theorem markSet_mono (r : Cycles m x P) (p : j ≤ h) :
    markSet m x P j ⊆ markSet m x P h := by
  intro z f
  change (P ∘ quad x)^[h] z ∈ labels m x
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [add_comm,iterate_add_apply]
  exact (r.maps.iterate k) f

public theorem labels_subset_markSet (r : Cycles m x P) (h : ℕ) :
    labels m x ⊆ markSet m x P h :=
  fun _ u => r.maps.iterate h u

/-- A physical island is cut out by the very same terminal disks
for either iterate T. Only the orbit of its mark uses the pushed map. -/
@[expose] public def PullCut (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (ψ φ : ℂ → ℂ)
    (s : ℝ) (G : ℕ → ℂ → ℂ) (k h : ℕ) (D : ℂ → Set ℂ) (T : ℂ → ℂ) (j : ℕ) :=
  ∀ i ≤ m, ∀ z, T^[j] z ∈ hole m x ψ φ s G k (h-j) i ↔
    ∃ a, (P ∘ quad x)^[j] a = (quad x)^[i] 0 ∧ z ∈ D a

/-- Multiplicity for any finite set of values of the raw iterate,
including critical values. -/
@[expose] public def PullCount (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (h : ℕ)
    (D : ℂ → Set ℂ) (j : ℕ) :=
  ∀ a ∈ markSet m x P h, ∀ U : Set ℂ, U.Finite →
    (D a ∩ ((quad x)^[j] ⁻¹' U)).Finite ∧
    (D a ∩ ((quad x)^[j] ⁻¹' U)).ncard ≤ 2^(criticalTimes x P j a).card * U.ncard

/-- The family at a single depth remembers the preimages at every
earlier stage, without choosing a new family for each iterate. -/
public structure Layered (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (ψ φ : ℂ → ℂ)
    (s : ℝ) (G : ℕ → ℂ → ℂ) (k h : ℕ) (D : ℂ → Set ℂ) : Prop where
  layer : DiskLayer (markSet m x P h) D
  primary : HasPrimaries m x ψ φ s G k h D
  cut : ∀ T : ℂ → ℂ, T = quad x ∨ T = P ∘ quad x →
    ∀ j ≤ h, PullCut m x P ψ φ s G k h D T j
  count : ∀ j ≤ h, PullCount m x P h D j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
