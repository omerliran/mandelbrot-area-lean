module

public import MandelbrotArea.FatouOrbitPeriodic
public import MandelbrotArea.SolidRoots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Injective iterates on a component without a critical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

public lemma body_pull (a : c ∈ M) (m : quad c x ∈ body c) : x ∈ body c := by
  apply bounded_of (B:=max ‖x‖ 2) a
  intro i
  cases i with
  | zero => exact le_max_left _ _
  | succ i =>
    rw [point,iterate_succ_apply]
    exact (m i).trans (le_max_right _ _)

public lemma interior_pull (a : c ∈ M) (m : quad c x ∈ interior (body c)) :
    x ∈ interior (body c) :=
  interior_mono (show quad c ⁻¹' body c ⊆ body c from fun _ h ↦ body_pull a h)
    (preimage_interior_subset_interior_preimage (entire c 1).continuous m)

public lemma no_zero (a : c ∈ M) (u : Repelling c) (m : x ∈ interior (body c)) :
    x ≠ 0 := fun e ↦ (on_julia a u).2 (e ▸ m)

private lemma arc_injective (a : c ∈ M) (u : Repelling c) (k : IsCompact S)
    (v : IsPreconnected S) (m : S ⊆ interior (body c)) : InjOn (quad c) S := by
  let T := quad c '' S
  have d : Continuous (quad c) := (entire c 1).continuous
  have t : IsCompact T := k.image d
  have h : T ⊆ interior (body c) := image_subset_iff.mpr fun _ w ↦ interior_forward (m w) 1
  have l : solid T ⊆ interior (body c) := by
    intro x b
    by_cases y : x ∈ T
    · exact h y
    exact interior_mono ((Envelope.mono (h.trans interior_subset)).trans (body_full c))
      (room b t.isClosed y)
  have r : solid (solid T) ⊆ solid T :=
    fun _ p f g B b e ↦ p _ g B b fun _ z ↦ z _ g B b e
  have e : c ∉ interior (body c) := by
    intro y
    have j : quad c 0 ∈ interior (body c) := by simpa [quad] using y
    exact no_zero a u (interior_pull a j) rfl
  obtain ⟨g,w,b⟩ := Envelope.root (Envelope.compact t) r
    (show Continuous (fun z : ℂ ↦ z-c) from continuous_id'.sub continuous_const)
    ((finite_singleton c).subset (fun _ z ↦ sub_eq_zero.mp z))
    (fun _ z j ↦ e (sub_eq_zero.mp j ▸ l z))
  let F := g ∘ quad c
  have o : Continuous F := w.comp d
  let A := {z : ℂ | F z = z}
  let B := {z : ℂ | F z = -z}
  have s : S ⊆ A ∪ B := by
    intro z f
    have i : F z ^ 2 = z ^ 2 := by
      unfold F
      rw [comp_apply,b _ (Envelope.subset T (mem_image_of_mem _ f)),quad,add_sub_cancel_right]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp i
  have j : S ⊆ A ∨ S ⊆ B := by
    by_contra! n
    obtain ⟨x,r₁,r₂⟩ := not_subset.mp n.1
    obtain ⟨y,s₁,s₂⟩ := not_subset.mp n.2
    obtain ⟨z,p,q,t⟩ := isPreconnected_closed_iff.mp v A B
      (isClosed_eq o continuous_id') (isClosed_eq o continuous_id'.neg) s
      ⟨y,s₁,(s s₁).resolve_right s₂⟩ ⟨x,r₁,(s r₁).resolve_left r₂⟩
    exact no_zero a u (m p) (by
      have H := (show F z = z from q).symm.trans (show F z = -z from t)
      linear_combination H/2)
  intro x p y q n
  have f : F x = F y := congrArg g n
  rcases j with j|j
  · exact (show F x = x from j p).symm.trans (f.trans (j q))
  exact neg_injective ((show F x = -x from j p).symm.trans (f.trans (j q)))

/-- Every iterate is injective on each component. A square root on the
entire hull of a path image distinguishes its two possible sheets. -/
public theorem component_inj (a : c ∈ M) (u : Repelling c) (o : IsOpen U)
    (b : IsPreconnected U) (r : U ⊆ interior (body c)) (n : ℕ) :
    InjOn ((quad c)^[n]) U := by
  intro x p y q h
  obtain ⟨γ,g⟩ := (o.isConnected_iff_isPathConnected.mp ⟨⟨x,p⟩,b⟩).joinedIn x p y q
  induction n with
  | zero => exact h
  | succ n ih =>
    let F := (quad c)^[n] ∘ γ
    have d : Continuous F := (entire c n).continuous.comp γ.continuous
    have s : range F ⊆ interior (body c) := by
      rintro _ ⟨t,rfl⟩
      exact interior_forward (r (g t)) n
    apply ih
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    apply arc_injective a u (isCompact_range d) (isPreconnected_range d) s _ _ h
    · exact ⟨0,congrArg ((quad c)^[n]) γ.source⟩
    · exact ⟨1,congrArg ((quad c)^[n]) γ.target⟩

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
