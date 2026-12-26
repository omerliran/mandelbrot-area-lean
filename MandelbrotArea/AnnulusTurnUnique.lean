module

public import MandelbrotArea.AnnulusTurnBasic

/-!
# Uniqueness of continuous path lifts in the disk and in an end strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {U : Set ℂ} {P : ℂ → ℂ} {γ β : I → ℂ}

public theorem Projection.path_unique (d : Projection U P) (o : IsOpen U)
    (c : Continuous γ) (b : Continuous β) (m : ∀ t, γ t ∈ disk) (n : ∀ t, β t ∈ disk)
    (e : ∀ t, P (γ t) = P (β t)) (v : γ 0 = β 0) : ∀ t, γ t = β t := by
  let G : I → disk := fun t => ⟨γ t,m t⟩
  let B : I → disk := fun t => ⟨β t,n t⟩
  intro t
  refine congrArg Subtype.val (show G t = B t from ?_)
  refine PreconnectedSpace.induction₂' (fun r s => G r = B r → G s = B s) ?_
    ⟨fun _ _ _ h k => k ∘ h⟩ 0 t (Subtype.ext v)
  intro r
  by_cases a : γ r = β r
  · obtain ⟨W,u,j⟩ := d.local_inj o (m r)
    have w : W ∈ 𝓝 (β r) := by rwa [← a]
    filter_upwards [c.continuousAt u,b.continuousAt w] with s h k
    exact ⟨fun _ => Subtype.ext (j h k (e s)),fun _ => Subtype.ext a⟩
  filter_upwards [(c.sub b).continuousAt.eventually_ne (sub_ne_zero.mpr a)] with s h
  exact ⟨fun p => (a (congrArg Subtype.val p)).elim,
    fun p => (sub_ne_zero.mp h (congrArg Subtype.val p)).elim⟩

public theorem Layout.path_unique (S : Layout Idx) (i : Idx)
    (c : Continuous γ) (b : Continuous β) (m : ∀ t, γ t ∈ band 1) (n : ∀ t, β t ∈ band 1)
    (e : ∀ t, S.strip i (γ t) = S.strip i (β t)) (v : γ 0 = β 0) : ∀ t, γ t = β t := by
  have k := (S.turn i).ordered.toEnds
  have a := k.unchannel_reg.continuousOn
  have q := S.cover.path_unique S.domain (a.comp_continuous c m) (a.comp_continuous b n)
    (fun t => k.to_disk (m t)) (fun t => k.to_disk (n t))
    (fun t => (k.project S.cover (m t)).symm.trans ((e t).trans (k.project S.cover (n t))))
    (congrArg (unchannel (S.left i) (S.right i)) v)
  exact fun t => k.reverse_chart.injOn (m t) (n t) (q t)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
