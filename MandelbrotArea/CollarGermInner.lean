module

public import MandelbrotArea.CollarGermPull
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact restrictions inside any prescribed neighborhood of the little filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

/-- The nested sources of the original map, without taking a higher iterate. -/
@[expose] public def layer (f : ℂ → ℂ) (U : Set ℂ) : ℕ → Set ℂ
  | 0 => U
  | n+1 => layer f U n ∩ f ⁻¹' layer f U n

public lemma layer_eq (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) :
    filled f (layer f U n) = filled f U := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layer,cut Subset.rfl,ih]

public lemma layers (d : QuadraticLike f U V) (h : (0:ℂ) ∈ filled f U) (n : ℕ) :
    QuadraticLike f (layer f U (n+1)) (layer f U n) := by
  induction n with
  | zero => exact pull d (h 1)
  | succ n ih =>
    apply pull ih
    have a : (0:ℂ) ∈ filled f (layer f U (n+1)) := (layer_eq f U _).symm ▸ h
    exact a 1

public lemma layer_bound (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) :
    layer f U n ⊆ U := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact inter_subset_left.trans ih

public lemma layers_survive (h : ∀ n, x ∈ layer f U n) : x ∈ filled f U := by
  intro n
  induction n generalizing x with
  | zero => exact h 0
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih fun i ↦ (h (i+1)).2

/-- The closure of the entire new target can be taken in any prescribed
neighborhood of the connected filled set. -/
public theorem inner (d : QuadraticLike f U V) (h : (0:ℂ) ∈ filled f U)
    (o : IsOpen S) (l : filled f U ⊆ S) :
    ∃ W D : Set ℂ, QuadraticLike f W D ∧ filled f W = filled f U ∧
      closure D ⊆ U ∩ S ∧ W = D ∩ f ⁻¹' D := by
  suffices ∃ n, closure (layer f U n) ⊆ U ∩ S by
    obtain ⟨n,j⟩ := this
    exact ⟨_,_,layers d h n,layer_eq _ _ _,j,rfl⟩
  by_contra! u
  let C := fun n ↦ closure (layer f U n) ∩ (U ∩ S)ᶜ
  have k (n) : IsCompact (C n) :=
    (d.relatively_compact.closure_of_subset ((layer_bound f U n).trans subset_closure)).inter_right
      (d.open_source.inter o).isClosed_compl
  have a (n) : C (n+1) ⊆ C n :=
    inter_subset_inter_left _ ((layers d h n).inside.trans subset_closure)
  have b (n) : (C n).Nonempty := by
    obtain ⟨x,v,j⟩ := Set.not_subset.mp (u n)
    exact ⟨x,v,j⟩
  obtain ⟨x,t⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C a b (k 0) (fun n ↦ (k n).isClosed)
  have y := layers_survive (f:=f) (U:=U) (x:=x)
    (fun n ↦ (layers d h n).inside (mem_iInter.mp t (n+1)).1)
  exact (mem_iInter.mp t 0).2 ⟨y 0,l y⟩

end Collar
end
end MandelbrotArea.Periods.Parapuzzle
