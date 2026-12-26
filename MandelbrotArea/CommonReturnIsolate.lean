module

public import MandelbrotArea.CommonReturnBasic
import Mathlib.Topology.TietzeExtension

/-!
# Isolation using only the restriction to the invariant compact set

A continuous extension agrees with the given map throughout every orbit
starting in the set. This also identifies the lifts used in the isolation
criterion, since all witnesses belong to that same set.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {A K : Set ℂ} {f : ℂ → ℂ}

/-- Apply the isolated-set criterion to a map continuous on K. -/
public theorem local_isolated (k : IsCompact K) (h : IsPreconnected K) (t : ContinuousOn f K)
    (v : MapsTo f K K) (a : IsClosed A) (w : K ∩ filled f A ⊆ interior A)
    (e : (K ∩ filled f A).Nonempty) (b : ∀ z ∈ K, f z ∈ filled f A → z ∈ filled f A)
    (l : ∀ z ∈ K, z ∉ filled f A → Envelope.Lifts f K z) : K ⊆ filled f A := by
  let _ : TietzeExtension.{0,0} ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let F : C(K,ℂ) := ⟨K.domRestrict f,continuousOn_iff_continuous_domRestrict.mp t⟩
  obtain ⟨g,d⟩ := F.exists_restrict_eq k.isClosed
  have eq : EqOn g f K := fun z i ↦ DFunLike.congr_fun d ⟨z,i⟩
  have it (n : ℕ) : EqOn ((g : ℂ → ℂ)^[n]) (f^[n]) K := by
    induction n with
    | zero => exact fun _ _ ↦ rfl
    | succ n ih =>
      intro z i
      rw [iterate_succ_apply',iterate_succ_apply',ih i,eq (v.iterate n i)]
  have same {z : ℂ} (i : z ∈ K) : z ∈ filled g A ↔ z ∈ filled f A := by
    change (∀ n : ℕ, (g : ℂ → ℂ)^[n] z ∈ A) ↔ ∀ n : ℕ, f^[n] z ∈ A
    exact forall_congr' fun n ↦ by rw [it n i]
  have inter : K ∩ filled g A = K ∩ filled f A :=
    Set.ext fun _ ↦ and_congr_right fun i ↦ same i
  have maps : MapsTo g K K := fun _ i ↦ (eq i).symm ▸ v i
  have back : ∀ z ∈ K, g z ∈ filled g A → z ∈ filled g A := by
    intro z i p
    rw [eq i] at p
    exact (same i).mpr (b z i ((same (v i)).mp p))
  have lifts : ∀ z ∈ K, z ∉ filled g A → Envelope.Lifts g K z := by
    intro z i out ε pos
    filter_upwards [l z i (fun s ↦ out ((same i).mpr s)) ε pos] with y lift n x j p
    obtain ⟨u,r,q,s⟩ := lift n x j ((it n j).symm.trans p)
    exact ⟨u,r,(it n r).trans q,s⟩
  have sub := Envelope.isolated k h g.continuous maps a (inter ▸ w) (inter ▸ e) back lifts
  exact fun _ i ↦ (same i).mp (sub i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
