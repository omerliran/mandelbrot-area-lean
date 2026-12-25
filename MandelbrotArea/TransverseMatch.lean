module

public import MandelbrotArea.TransverseTransport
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
# Comparing different extensions on the selected locus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Local injectivity is only required over a chosen set in the source. -/
@[expose] public def LocalInj (f : ℂ → ℂ) (X : Set ℂ) (x : ℂ) : Prop :=
  ∃ D ∈ 𝓝 x, InjOn f (D ∩ X)

/-- The slice represents the given map near x, after translating the
source. Outside X it may use an arbitrary extension avoiding E. -/
@[expose] public def Represents (g : ℂ → ℂ) (E : Set ℂ) (f : ℂ → ℂ) (X : Set ℂ)
    (x : ℂ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℂ), (g t ∈ E ↔ x+t ∈ X) ∧ (x+t ∈ X → g t = f (x+t))

public lemma Represents.to_slice (l : Represents g E f X x)
    (h : LocalInj f X x) : LocalInj g (g ⁻¹' E) 0 := by
  obtain ⟨D,o,d⟩ := h
  have p : Tendsto (fun z : ℂ ↦ x+z) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ x+z) 0 from
      continuousAt_const.add continuousAt_id).tendsto
  let A := {t | (g t ∈ E ↔ x+t ∈ X) ∧ (x+t ∈ X → g t = f (x+t))}
  refine ⟨A ∩ (fun z ↦ x+z) ⁻¹' D,inter_mem l (p o),?_⟩
  intro a m b n j
  have r := m.1.1.1.mp m.2
  have s := n.1.1.1.mp n.2
  exact add_left_cancel (d ⟨m.1.2,r⟩ ⟨n.1.2,s⟩
    ((m.1.1.2 r).symm.trans (j.trans (n.1.1.2 s))))

public lemma Represents.from_slice (l : Represents g E f X x) :
    ∀ᶠ y in 𝓝 x, LocalInj g (g ⁻¹' E) (y-x) → LocalInj f X y := by
  have t : Tendsto (fun z : ℂ ↦ z-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ z-x) x from
      continuousAt_id.sub continuousAt_const).tendsto
  let A := {z | (g (z-x) ∈ E ↔ z ∈ X) ∧ (z ∈ X → g (z-x) = f z)}
  have b : A ∈ 𝓝 x := by
    simpa only [A,Filter.Eventually,add_sub_cancel] using t.eventually l
  filter_upwards [eventually_eventually_nhds.mpr b] with y v
  rintro ⟨D,h,d⟩
  have c : ContinuousAt (fun z : ℂ ↦ z-x) y := continuousAt_id.sub continuousAt_const
  refine ⟨A ∩ (fun z ↦ z-x) ⁻¹' D,inter_mem v (c.preimage_mem_nhds h),?_⟩
  intro a m b n j
  exact sub_left_inj.mp (d ⟨m.1.2,m.1.1.1.mpr m.2⟩ ⟨n.1.2,n.1.1.1.mpr n.2⟩
    ((m.1.1.2 m.2).trans (j.trans (n.1.1.2 n.2).symm)))

public lemma Represents.from_null (l : Represents g E f X x)
    (h : NullAt g T 0) : ∃ D ∈ 𝓝 x, volume (D ∩ (X ∩ f ⁻¹' T)) = 0 := by
  obtain ⟨D,d,k⟩ := h
  let A := {t | (g t ∈ E ↔ x+t ∈ X) ∧ (x+t ∈ X → g t = f (x+t))}
  let J := (fun z : ℂ ↦ z-x) ⁻¹' (A ∩ D)
  have c : Tendsto (fun z : ℂ ↦ z-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ z-x) x from
      continuousAt_id.sub continuousAt_const).tendsto
  refine ⟨J,c (inter_mem l d),?_⟩
  rw [← measure_preimage_add volume x]
  refine measure_mono_null ?_ k
  intro z e
  have w : z ∈ A ∩ D := by simpa [J] using e.1
  exact ⟨w.2,show g z ∈ T from (w.1.2 e.2.1).symm ▸ (show f (x+z) ∈ T from e.2.2)⟩

public lemma Surface.injective_at (l : Surface F U V E) (o : a ∈ U) (b : x ∈ V)
    (h : Order (fun z ↦ F a z - w) x 1) : LocalInj (F a) (F a ⁻¹' E) x := by
  obtain ⟨r,p,i,δ,d,_,j⟩ := l.tube_at o b h
  have y := (l.slice o).continuousAt (l.domain.mem_nhds b)
  have u : ball w δ ∈ 𝓝 (F a x) := by
    rw [sub_eq_zero.mp h.1]
    exact ball_mem_nhds _ d
  refine ⟨closedBall x r ∩ F a ⁻¹' ball w δ,inter_mem (closedBall_mem_nhds _ p)
    (y.preimage_mem_nhds u),?_⟩
  intro z m v n e
  exact (j _ (mem_ball_self d) _ ⟨m.1.2,m.2⟩).unique ⟨m.1.1,rfl⟩ ⟨n.1.1,e.symm⟩

public lemma Axis.only_of_injective (l : Axis F U V E x w) (o : a ∈ U)
    (h : LocalInj (F a) (F a ⁻¹' E) x)
    (m : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w) :
    Order (fun y ↦ F a y - w) x 1 := by
  obtain ⟨D,b,j⟩ := h
  have u := l.mark _ o
  have v : F a x ∈ E := u.symm ▸ l.value
  have c : ∃ y ∈ V, ∃ z ∈ V, F a y ≠ F a z := by
    have r := inter_mem b (l.domain.mem_nhds l.point)
    obtain ⟨z,⟨k,t⟩,i⟩ := (Eventually.and (mem_nhdsWithin_of_mem_nhds r)
      (eventually_mem_nhdsWithin (a:=x) (s:={x}ᶜ))).exists
    exact ⟨z,t,x,l.point,fun e ↦ i (j ⟨k,show F a z ∈ E from e.symm ▸ v⟩
      ⟨mem_of_mem_nhds b,v⟩ e)⟩
  rw [← u]
  exact (l.positive o c l.point v).simple_of_inj (E:=E) (U:=D ∩ V) (inter_mem b (l.domain.mem_nhds l.point))
    ((l.slice o).mono inter_subset_right)
    (fun _ t _ r ↦ j ⟨t.1.1,t.2⟩ ⟨r.1.1,r.2⟩) (by rw [u]; exact m)

end
end MandelbrotArea.Periods.Parapuzzle
