module

public import MandelbrotArea.TransverseInterpolate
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
# Null pullback for a selected locus by local interpolation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

public theorem countable_not_localInj
    (l : ∀ x ∈ X, ∀ᶠ y in 𝓝[≠] x, y ∈ X → LocalInj f X y) :
    {x ∈ X | ¬ LocalInj f X x}.Countable := by
  refine IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_iff_nhdsNE.mpr ?_)
  intro x b
  rw [inf_principal_eq_bot]
  filter_upwards [l _ b.1] with y m
  exact fun t ↦ t.2 (m t.1)

public theorem countable_bad (l : ∀ x ∈ X, Interpolates f X E x)
    (h : ∀ x ∈ X, ¬∀ᶠ y in 𝓝 x, y ∈ X ∧ f y = f x) :
    {x ∈ X | ¬ LocalInj f X x}.Countable :=
  countable_not_localInj fun _ t ↦ (l _ t).punctured (h _ t)

private lemma patch_null (l : ∀ x ∈ X, ∃ D ∈ 𝓝 x, volume (D ∩ X) = 0) :
    volume X = 0 := by
  choose! A b m using l
  obtain ⟨T,k,g,i⟩ := IsLindelof.of_coe.elim_nhds_subcover A b
  refine measure_mono_null (t:=⋃ t ∈ T, A t ∩ X) ?_ ((measure_biUnion_null_iff k).mpr
    (fun t h ↦ m _ (g _ h)))
  intro x e
  obtain ⟨t,r⟩ := mem_iUnion.mp (i e)
  obtain ⟨p,s⟩ := mem_iUnion.mp r
  exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨p,s,e⟩⟩

public theorem selected_null (u : MapsTo f X E)
    (k : {x ∈ X | ¬ LocalInj f X x}.Countable)
    (l : ∀ x ∈ X, LocalInj f X x → ∀ B ⊆ E, volume B = 0 →
      ∃ D ∈ 𝓝 x, volume (D ∩ (X ∩ f ⁻¹' B)) = 0)
    (n : volume T = 0) : volume (X ∩ f ⁻¹' T) = 0 := by
  let S := {x ∈ X ∩ f ⁻¹' T | LocalInj f X x}
  have g : S ⊆ X ∩ f ⁻¹' (T ∩ E) :=
    fun _ e ↦ ⟨e.1.1,e.1.2,u e.1.1⟩
  have a : volume S = 0 := by
    apply patch_null
    intro x e
    obtain ⟨D,b,j⟩ := l x e.1.1 e.2 (T ∩ E)
      inter_subset_right (measure_mono_null inter_subset_left n)
    exact ⟨D,b,measure_mono_null (inter_subset_inter_right D g) j⟩
  refine measure_mono_null ?_ (measure_union_null a (k.measure_zero volume))
  intro x m
  exact (em (LocalInj f X x)).imp (fun b ↦ ⟨m,b⟩) (fun b ↦ ⟨m.1,b⟩)

/-- Null pullback for a map admitting local analytic interpolations to
translations. The only nonconstancy condition is the exclusion of a full
open disk on which the selected map is constant. There are no measurability
or regularity hypotheses on X or the null set T. -/
public theorem interpolation_pullback (l : ∀ x ∈ X, Interpolates f X E x)
    (h : ∀ x ∈ X, ¬∀ᶠ y in 𝓝 x, y ∈ X ∧ f y = f x)
    (n : volume T = 0) : volume (X ∩ f ⁻¹' T) = 0 := by
  refine selected_null (E:=E) ?_ (countable_bad l h) ?_ n
  · intro x e
    obtain ⟨_,_,_,p,_⟩ := l _ e
    exact p.value
  exact fun _ e k _ b v ↦ (l _ e).null_at k b v

end
end MandelbrotArea.Periods.Parapuzzle
