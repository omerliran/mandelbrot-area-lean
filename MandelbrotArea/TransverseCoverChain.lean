module

public import MandelbrotArea.TransverseCoverGerm
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Choose

/-!
# Continuation through an open cover of a connected parameter path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex
namespace Overlap

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

@[expose] public def viable (F : ℂ → ℂ → ℂ) (E T : Set ℂ) :=
  closure {z | Good E T (F z)}

public lemma Patch.witness (h : Patch F G U V E w) (o : a ∈ U)
    (t : a ∈ viable F E T) : ∃ z ∈ U, Good E T (F z) :=
  mem_closure_iff_nhds.mp t _ (h.axis.base.mem_nhds o)

public lemma Patch.whole (h : Patch F G U V E w) (m : T ⊆ E)
    (r : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w) (o : a ∈ U) (l : a ∈ viable F E T) :
    U ⊆ viable F E T := by
  obtain ⟨z,q,j⟩ := h.witness o l
  intro b s
  rw [viable,mem_closure_iff_nhds]
  intro X v
  exact ((Eventually.and (mem_nhdsWithin_of_mem_nhds v)
    (h.dense m r q j s))).exists

/-- The horizontal set may be an arc. Only the individual charts
require open complex neighborhoods. -/
public structure Chain (F : ℂ → ℂ → ℂ) (S E : Set ℂ) (w : ℂ) : Prop where
  connected : IsPreconnected S
  cover : ∀ s ∈ S, ∃ (G : ℂ → ℂ → ℂ) (U V : Set ℂ), s ∈ U ∧ Patch F G U V E w

public theorem Chain.continue_at (h : Chain F S E w) (m : T ⊆ E)
    (r : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w) (o : a ∈ S) (l : a ∈ viable F E T)
    (j : b ∈ S) : b ∈ viable F E T := by
  let P := fun s ↦ s ∈ viable F E T
  have e : P a ↔ P b := by
    refine h.connected.induction₂ (fun s t ↦ P s ↔ P t) ?_
      (fun _ _ _ _ _ _ u v ↦ u.trans v) (fun _ _ _ _ u ↦ u.symm) o j
    intro s k
    obtain ⟨G,U,V,d,p⟩ := h.cover _ k
    filter_upwards [mem_nhdsWithin_of_mem_nhds (p.axis.base.mem_nhds d)] with x t
    exact ⟨fun u ↦ p.whole m r d u t,fun u ↦ p.whole m r t u d⟩
  exact e.mp l

public lemma Patch.isolated (h : Patch F G U V E w) (m : T ⊆ E)
    (r : ¬∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w) (o : a ∈ U)
    (u : LocalInj (F a) (F a ⁻¹' E) 0) : NullAt (F a) T 0 := by
  apply (h.agree _ o).null m
  obtain ⟨D,b,i⟩ := (h.agree _ o).symm.localInj u
  have v : ∀ᶠ y in 𝓝 w, ¬(y ∈ E ∧ y ≠ w) := not_frequently.mp r
  have z : Tendsto (G a) (𝓝 0) (𝓝 w) := by
    rw [← h.axis.mark _ o]
    exact ((h.axis.slice o).continuousAt (h.axis.domain.mem_nhds h.axis.point)).tendsto
  let A := {y | ¬(G a y ∈ E ∧ G a y ≠ w)}
  refine ⟨D ∩ A,inter_mem b (z.eventually v),measure_mono_null ?_ (measure_singleton (0:ℂ))⟩
  intro y t
  have e : G a y = w := by_contradiction (fun q ↦ t.1.2 ⟨m t.2,q⟩)
  exact i ⟨t.1.1,m t.2⟩ ⟨mem_of_mem_nhds b,show G a 0 ∈ E by
      rw [h.axis.mark _ o];exact h.axis.value⟩ (e.trans (h.axis.mark _ o).symm)

/-- Propagation using only local data on open patches. The extensions
may be incompatible outside the selected locus. -/
public theorem Chain.transfer (h : Chain F S E w) (m : T ⊆ E) (o : a ∈ S)
    (l : Good E T (F a)) (j : b ∈ S)
    (u : LocalInj (F b) (F b ⁻¹' E) 0) : NullAt (F b) T 0 := by
  obtain ⟨G,U,V,d,p⟩ := h.cover _ j
  by_cases r : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w
  · have q := h.continue_at m r o (subset_closure l) j
    obtain ⟨z,t,k⟩ := p.witness d q
    exact p.transfer m r t k d u
  exact p.isolated m r d u

end Overlap
end
end MandelbrotArea.Periods.Parapuzzle
