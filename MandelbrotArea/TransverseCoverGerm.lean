module

public import MandelbrotArea.TransversePullback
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
# Transferring nullity through compatible germs on a transverse disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex
namespace Overlap

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- The extensions need agree only on the selected germ. -/
@[expose] public def Same (f g : ℂ → ℂ) (E : Set ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), (f z ∈ E ↔ g z ∈ E) ∧ (f z ∈ E → f z = g z)

public lemma Same.symm (h : Same f g E) : Same g f E :=
  h.mono fun _ j ↦ ⟨j.1.symm,fun k ↦ (j.2 (j.1.mpr k)).symm⟩

public lemma Same.represent {u : ℂ → ℂ} (h : Same f g E) (l : Represents g E u X x) :
    Represents f E u X x := by
  filter_upwards [h,l] with z i j
  exact ⟨i.1.trans j.1,fun k ↦ (i.2 (i.1.mpr (j.1.mpr k))).trans (j.2 k)⟩

public lemma Same.localInj (h : Same f g E) (l : LocalInj g (g ⁻¹' E) 0) :
    LocalInj f (f ⁻¹' E) 0 := by
  have d : Represents f E g (g ⁻¹' E) 0 := by
    filter_upwards [h] with z u
    simp only [zero_add,mem_preimage]
    exact ⟨u.1,fun v ↦ u.2 (u.1.mpr v)⟩
  exact d.to_slice l

public lemma Same.null (h : Same f g E) (m : T ⊆ E) (l : NullAt g T 0) :
    NullAt f T 0 := by
  obtain ⟨D,p,b⟩ := l
  let A := {z | (f z ∈ E ↔ g z ∈ E) ∧ (f z ∈ E → f z = g z)}
  refine ⟨A ∩ D,inter_mem h p,measure_mono_null ?_ b⟩
  exact fun z t ↦ ⟨t.1.2,show g z ∈ T from (t.1.1.2 (m t.2)) ▸ (show f z ∈ T from t.2)⟩

@[expose] public def Good (E T : Set ℂ) (f : ℂ → ℂ) : Prop :=
  LocalInj f (f ⁻¹' E) 0 ∧ NullAt f T 0

public lemma Same.good (h : Same f g E) (m : T ⊆ E) (l : Good E T g) : Good E T f :=
  ⟨h.localInj l.1,h.null m l.2⟩

public lemma translated (h : ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ E → f z = w+z)
    (m : T ⊆ E) (n : volume T = 0) : Good E T f := by
  let A := {z | f z ∈ E → f z = w+z}
  refine ⟨⟨A,h,?_⟩,⟨A,h,measure_mono_null ?_
    ((measurePreserving_add_left volume w).preimage_null n)⟩⟩
  · exact fun y a z b e ↦ add_left_cancel ((a.1 a.2).symm.trans (e.trans (b.1 b.2)))
  exact fun z y ↦ show w+z ∈ T from (y.1 (m y.2)) ▸ (show f z ∈ T from y.2)

/-- One chart controlling the common germs at a neighborhood of
horizontal parameters. Agreement in the transverse coordinate need
not hold on a common radius. -/
public structure Patch (F G : ℂ → ℂ → ℂ) (U V E : Set ℂ) (w : ℂ) : Prop where
  axis : Axis G U V E 0 w
  connected : IsPreconnected U
  agree : ∀ s ∈ U, Same (F s) (G s) E

public lemma Patch.dense (h : Patch F G U V E w) (m : T ⊆ E)
    (r : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w) (o : a ∈ U) (l : Good E T (F a))
    (s : b ∈ U) : ∀ᶠ z in 𝓝[≠] b, Good E T (F z) := by
  have d := h.axis
  have j := (h.agree _ o).symm.good m l
  have k := d.only_of_injective o j.1 r
  have v := d.only_of_simple o k
  have c (s) (p : s ∈ U) : CutAt (Fiber G w) s 0 := by
    rw [← d.mark _ p]
    exact d.cut _ p _ d.point (by rw [d.mark _ p]; exact d.value)
  have t := (only_sheet_region d.base h.connected c o v).2.2 b s
  filter_upwards [t,mem_nhdsWithin_of_mem_nhds (d.base.mem_nhds s)] with z i y
  have p := d.transport_order h.connected o v y i k
  exact (h.agree z y).good m ⟨d.injective_at y d.point p,
    (d.transfer h.connected m o k y p).mp j.2⟩

public lemma Patch.transfer (h : Patch F G U V E w) (m : T ⊆ E)
    (r : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w) (o : a ∈ U) (l : Good E T (F a))
    (s : b ∈ U) (u : LocalInj (F b) (F b ⁻¹' E) 0) : NullAt (F b) T 0 := by
  have j := (h.agree _ o).symm.good m l
  have k := h.axis.only_of_injective o j.1 r
  have v := h.axis.only_of_injective s ((h.agree _ s).symm.localInj u) r
  exact (h.agree _ s).null m ((h.axis.transfer h.connected m o k s v).mp j.2)

end Overlap
end
end MandelbrotArea.Periods.Parapuzzle
