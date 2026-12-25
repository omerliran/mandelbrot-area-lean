module

public import MandelbrotArea.GraphLocus
public import MandelbrotArea.PrincipalNestInjectivity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Connectedness after avoiding the exceptional interpolation parameters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Perturbation

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {Z : Set (ℂ × ℂ)}

private lemma puncture (x : ℂ) (p : 0 < r) :
    IsPreconnected (closedBall x r ∩ {x}ᶜ) := by
  have h : (fun z ↦ z+x) '' {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ r} =
      closedBall x r ∩ {x}ᶜ := by
    ext w
    constructor
    · rintro ⟨z,⟨a,b⟩,rfl⟩
      simp only [mem_inter_iff,mem_closedBall,dist_eq_norm,add_sub_cancel_right,
        mem_compl_iff,mem_singleton_iff]
      exact ⟨b,fun e ↦ (norm_pos_iff.mp a) (add_eq_right.mp e)⟩
    rintro ⟨b,m⟩
    exact ⟨w-x,⟨norm_pos_iff.mpr (sub_ne_zero.mpr m),by
      rw [← dist_eq_norm]; exact mem_closedBall.mp b⟩,sub_add_cancel _ _⟩
  rw [← h]
  exact (isConnected_puncturedClosedBall p).isPreconnected.image _
    (continuous_id'.add continuous_const).continuousOn

/-- Removing a relatively closed discrete set from a connected open
plane region does not disconnect it. -/
public theorem through_punctures (b : IsPreconnected U) (s : S ⊆ U)
    (p : ∀ x ∈ U, ∀ᶠ z in 𝓝[≠] x, z ∈ S) : IsPreconnected S := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B a d v e
  let E := fun (A : Set ℂ) ↦ interior {z | z ∈ S → z ∈ A}
  have h (A : Set ℂ) (a : IsOpen A) : A ⊆ E A :=
    a.subset_interior_iff.mpr (fun _ m _ ↦ m)
  have m : U ⊆ E A ∪ E B := by
    intro x q
    by_cases l : x ∈ S
    · exact (union_subset_union (h A a) (h B d)) (v l)
    obtain ⟨r,g,t⟩ := Metric.mem_nhdsWithin_iff.mp (p x q)
    let T := closedBall x (r/2) ∩ {x}ᶜ
    have t₀ : T ⊆ S :=
      fun _ m ↦ t ⟨closedBall_subset_ball (half_lt_self g) m.1,m.2⟩
    have i (V : Set ℂ) (u : T ⊆ V) : x ∈ E V := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [closedBall_mem_nhds x (half_pos g)] with y k
      intro n
      exact u ⟨k,show y ≠ x from fun r ↦ l (r ▸ n)⟩
    have j : T ∩ (A ∩ B) = ∅ := subset_empty_iff.mp
      (fun _ m ↦ e.subset ⟨t₀ m.1,m.2⟩)
    exact (isPreconnected_iff_subset_of_disjoint.mp (puncture x (half_pos g))
      _ _ a d (t₀.trans v) j).imp (i A) (i B)
  have w : U ∩ (E A ∩ E B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨t,l,r⟩
    have L : ∀ᶠ z in 𝓝 x, z ∈ S → z ∈ A := mem_interior_iff_mem_nhds.mp l
    have R : ∀ᶠ z in 𝓝 x, z ∈ S → z ∈ B := mem_interior_iff_mem_nhds.mp r
    obtain ⟨z,u,i,j⟩ := ((p x t).and ((L.and R).filter_mono nhdsWithin_le_nhds)).exists
    exact notMem_empty z (e.subset (show z ∈ S ∩ (A ∩ B) from ⟨u,i u,j u⟩))
  have g (V : Set ℂ) (h : U ⊆ E V) : S ⊆ V := fun _ z ↦ interior_subset (h (s z)) z
  exact (isPreconnected_iff_subset_of_disjoint.mp b _ _ isOpen_interior isOpen_interior
    m w).imp (g A) (g B)

/-- The parameters with an isolating bidisk form a connected open set
if any one of them exists. Thus the mark can be followed between any
two such parameters, avoiding possible collisions. -/
public theorem only_sheet_region (o : IsOpen U) (b : IsPreconnected U)
    (h : ∀ z ∈ U, CutAt Z z y) (a₀ : a ∈ U) (u : OnlySheet Z a y) :
    IsOpen {z ∈ U | OnlySheet Z z y} ∧ IsPreconnected {z ∈ U | OnlySheet Z z y} ∧
      ∀ x ∈ U, ∀ᶠ z in 𝓝[≠] x, OnlySheet Z z y := by
  have n : (a,y) ∉ interior Z := by
    intro t
    have f : ∀ᶠ z in 𝓝 (a,y), z ∈ Z := mem_interior_iff_mem_nhds.mp t
    have s : ∀ᶠ z in 𝓝 y, z = y :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        ((f.and u).mono (fun _ q ↦ q.2 q.1))
    obtain ⟨z,r,w⟩ := ((s.filter_mono (nhdsWithin_le_nhds (s:={y}ᶜ))).and
      eventually_mem_nhdsWithin).exists
    exact w r
  have k (x) (l : x ∈ U) := (h x l).punctured
    (mt (axis_interior b h a₀ l).mpr n)
  refine ⟨isOpen_iff_mem_nhds.mpr (fun x m ↦ inter_mem (o.mem_nhds m.1) m.2.near),
    through_punctures b (fun _ e ↦ e.1) ?_,k⟩
  intro x l
  exact (Eventually.and (mem_nhdsWithin_of_mem_nhds (o.mem_nhds l)) (k x l))

end
end MandelbrotArea.Periods.Parapuzzle
