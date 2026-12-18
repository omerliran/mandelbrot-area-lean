module

public import MandelbrotArea.RadialSumRemote
public import MandelbrotArea.Cells
public import MandelbrotArea.Positive
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The boundary of each exact-period layer lies on its neutral locus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

public lemma closed_witness {X : Type*} [TopologicalSpace X] {S : X → ℂ → Prop}
    (r : ℝ) (h : IsClosed {y : X × ℂ | S y.1 y.2}) :
    IsClosed {x : X | ∃ z ∈ closedBall (0:ℂ) r, S x z} := by
  let B := closedBall (0:ℂ) r
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let t := {y : X × B | S y.1 y.2.val}
  have i : IsClosed t :=
    h.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have u : {x : X | ∃ z ∈ closedBall (0:ℂ) r, S x z} = Prod.fst '' t := by
    ext x
    constructor
    · rintro ⟨z,v,d⟩
      exact ⟨(x,⟨z,v⟩),d,rfl⟩
    · rintro ⟨⟨x,z⟩,d,rfl⟩
      exact ⟨z,z.property,d⟩
  rw [u]
  exact isClosedMap_fst_of_compactSpace _ i

public lemma periodic_bound (e : c ∈ M) (h : 0 < p) (d : (orbit c z p).1 = z) : ‖z‖ ≤ 2 := by
  by_contra! t
  have v (n : ℕ) (b : ‖z‖ ≤ ‖point c z n‖) : ‖z‖ < ‖point c z (n+1)‖ := by
    have i := norm_sub_norm_le (point c z n ^ 2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at i
    rw [point_step,quad]
    nlinarith [show ‖c‖ ≤ 2 from critical_bound e 0]
  have y (n : ℕ) : ‖z‖ ≤ ‖point c z n‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (v n ih).le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have k : point c z (n+1) = z := (state c z _).1.symm.trans d
  exact (v n (y n)).ne (congrArg norm k.symm)

public lemma near_layer (h : 0 < p) (u : c ∈ closure (layer p)) :
    ∃ z ∈ closedBall (0:ℂ) 2, (orbit c z p).1 = z ∧ ‖(orbit c z p).2‖ ≤ 1 := by
  let S (x z : ℂ) := (orbit x z p).1 = z ∧ ‖(orbit x z p).2‖ ≤ 1
  have a : IsClosed {y : ℂ × ℂ | S y.1 y.2} :=
    (isClosed_eq (continuous_orbit p).fst continuous_snd).inter
      (isClosed_le (continuous_orbit p).snd.norm continuous_const)
  refine closure_minimal ?_ (closed_witness 2 a) u
  intro x e
  have t := (mem_layer.mp e).1
  obtain ⟨z,d,m⟩ := t
  exact ⟨z,mem_closedBall_zero_iff.mpr (periodic_bound
    (test_subset p (mem_layer.mp e).1) h d),d,m.le⟩

public theorem barrier (h : 0 < p) : frontier (layer p) ⊆ Periods.level p 1 := by
  intro c e
  rw [frontier,(isOpen_layer p).interior_eq] at e
  obtain ⟨z,_,a,d⟩ := near_layer h e.1
  rcases d.eq_or_lt with y|y
  · exact ⟨z,a,y⟩
  have v : c ∈ ⋃ n, layer n := by rw [union_layer]; exact mem_iUnion.mpr ⟨p,z,a,y⟩
  obtain ⟨j,u⟩ := mem_iUnion.mp v
  obtain ⟨x,m,l⟩ := mem_closure_iff_nhds.mp e.1 _ ((isOpen_layer j).mem_nhds u)
  exact False.elim (Set.disjoint_left.mp (layer_disjoint (fun t : j = p ↦ e.2 (t ▸ u))) m l)

public lemma uniform_layer (h : 0 < p) {S : Set ℂ} (d : IsPreconnected S)
    (u : ∀ z ∈ S, z ∉ Periods.level p 1) (e : a ∈ S) (f : c ∈ S) :
    a ∈ layer p → c ∈ layer p := by
  intro i
  by_contra v
  have j : S ⊆ layer p ∪ (closure (layer p))ᶜ := by
    intro x m
    rcases em (x ∈ layer p) with k|k
    · exact Or.inl k
    · exact Or.inr fun g ↦ u x m (barrier h (by
        rw [frontier,(isOpen_layer p).interior_eq]; exact ⟨g,k⟩))
  obtain ⟨x,_,y,z⟩ := d _ _ (isOpen_layer p) isClosed_closure.isOpen_compl j
    ⟨a,e,i⟩ ⟨c,f,(j f).resolve_left v⟩
  exact z (subset_closure y)

public lemma neutral_mark (h : 0 < p) (d : c ∈ Periods.level p 1) :
    ∃ z ∈ square, (orbit c z p).1 = z ∧ ‖(orbit c z p).2‖ = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have y := NeutralCycle.boundary (show c ∈ neutral from mem_iUnion.mpr ⟨n,d⟩)
  have u : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
  obtain ⟨z,v,j⟩ := d
  have e := periodic_bound (u.frontier_subset y) h v
  have f {x : ℝ} (a : |x| ≤ 2) : x ∈ Ico (-3:ℝ) 3 := by
    obtain ⟨k,l⟩ := abs_le.mp a
    constructor <;> linarith
  exact ⟨z,⟨f ((Complex.abs_re_le_norm _).trans e),
    f ((Complex.abs_im_le_norm _).trans e)⟩,v,j⟩

end
end MandelbrotArea.Periods.RadialSum
