module

public import MandelbrotArea.TransverseMatch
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
# Interpolation to an ordinary translation on the selected locus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- At the ordinary quadratic endpoint the marked straightening agrees
with a translation on the selected locus. Nothing else needs to be
known about the extension there. -/
public theorem Axis.transfer_translation (l : Axis F U V E 0 w) (k : IsPreconnected U)
    (o : (0:ℂ) ∈ U) (j : (1:ℂ) ∈ U) (g : LocalInj (F 0) (F 0 ⁻¹' E) 0)
    (h : ∀ᶠ t in 𝓝 (0:ℂ), F 1 t ∈ E → F 1 t = w+t)
    (m : T ⊆ E) (n : volume T = 0) : NullAt (F 0) T 0 := by
  by_cases u : ∃ᶠ v in 𝓝 w, v ∈ E ∧ v ≠ w
  · let A := {t | F 1 t ∈ E → F 1 t = w+t}
    have v : LocalInj (F 1) (F 1 ⁻¹' E) 0 := by
      refine ⟨A,h,?_⟩
      intro y a z b e
      exact add_left_cancel ((a.1 a.2).symm.trans (e.trans (b.1 b.2)))
    apply (l.transfer k m o (l.only_of_injective o g u) j (l.only_of_injective j v u)).mpr
    refine ⟨A,h,measure_mono_null ?_ ((measurePreserving_add_left volume w).preimage_null n)⟩
    intro z y
    exact show w+z ∈ T from (y.1 (m y.2)) ▸ (show F 1 z ∈ T from y.2)
  obtain ⟨D,b,i⟩ := g
  have v : ∀ᶠ y in 𝓝 w, ¬(y ∈ E ∧ y ≠ w) := not_frequently.mp u
  have z : Tendsto (F 0) (𝓝 0) (𝓝 w) := by
    rw [← l.mark _ o]
    exact ((l.slice o).continuousAt (l.domain.mem_nhds l.point)).tendsto
  let A := {y | ¬(F 0 y ∈ E ∧ F 0 y ≠ w)}
  refine ⟨D ∩ A,inter_mem b (z.eventually v),measure_mono_null ?_ (measure_singleton (0:ℂ))⟩
  intro y t
  have e : F 0 y = w := by_contradiction (fun q ↦ t.1.2 ⟨m t.2,q⟩)
  exact i ⟨t.1.1,m t.2⟩ ⟨mem_of_mem_nhds b,show F 0 0 ∈ E by rw [l.mark _ o];exact l.value⟩
    (e.trans (l.mark _ o).symm)

/-- Existence of an interpolation at a given point. Both endpoints are
specified on the selected locus. The transverse domain and extension
can vary from point to point. -/
@[expose] public def Interpolates (f : ℂ → ℂ) (X E : Set ℂ) (x : ℂ) : Prop :=
  ∃ (F : ℂ → ℂ → ℂ) (U V : Set ℂ), Axis F U V E 0 (f x) ∧
    IsPreconnected U ∧ 0 ∈ U ∧ 1 ∈ U ∧ Represents (F 0) E f X x ∧
      ∀ᶠ t in 𝓝 (0:ℂ), F 1 t ∈ E → F 1 t = f x + t

public lemma Interpolates.null_at (l : Interpolates f X E x)
    (g : LocalInj f X x) (m : T ⊆ E) (n : volume T = 0) :
    ∃ D ∈ 𝓝 x, volume (D ∩ (X ∩ f ⁻¹' T)) = 0 := by
  obtain ⟨_,_,_,a,k,o,j,b,h⟩ := l
  exact b.from_null (a.transfer_translation k o j (b.to_slice g) h m n)

/-- One chart at the source suffices to isolate the nonsimple points. -/
public lemma Axis.punctured_selected (a : Axis F U V E 0 (f x)) (o : (0:ℂ) ∈ U)
    (b : Represents (F 0) E f X x)
    (h : ¬∀ᶠ y in 𝓝 x, y ∈ X ∧ f y = f x) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ X → LocalInj f X y := by
  have j : Tendsto (fun z : ℂ ↦ z-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ z-x) x from
      continuousAt_id.sub continuousAt_const).tendsto
  have d : ∃ y ∈ V, ∃ z ∈ V, F 0 y ≠ F 0 z := by
    by_contra! q
    apply h
    filter_upwards [j.eventually b,j (a.domain.mem_nhds a.point)] with y k i
    have t := (q _ i _ a.point).trans (a.mark _ o)
    simp only [add_sub_cancel] at k
    have n := k.1.mp (show F 0 (y-x) ∈ E from t.symm ▸ a.value)
    exact ⟨n,(k.2 n).symm.trans t⟩
  have e := punctured_simple (a.domain.mem_nhds a.point) (a.slice o)
    (show F 0 0 ∈ E by rw [a.mark _ o]; exact a.value)
    (fun _ p t ↦ a.positive o d p t)
  have u := j.eventually (eventually_nhdsWithin_iff.mp e)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [u,j.eventually b,b.from_slice,j (a.domain.mem_nhds a.point)] with y t k r v
  intro m n
  simp only [add_sub_cancel] at k
  exact r (a.injective_at o v (t (sub_ne_zero.mpr m) (k.1.mpr n)))

/-- Local nonconstancy only needs to be checked for the original map,
on disks contained in its selected locus. -/
public lemma Interpolates.punctured (l : Interpolates f X E x)
    (h : ¬∀ᶠ y in 𝓝 x, y ∈ X ∧ f y = f x) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ X → LocalInj f X y := by
  obtain ⟨F,U,V,a,_,o,_,b,_⟩ := l
  exact a.punctured_selected o b h

end
end MandelbrotArea.Periods.Parapuzzle
