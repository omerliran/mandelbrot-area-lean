module

public import MandelbrotArea.RestrictedStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nested restrictions under iteration

The intersection of the two filled sets contains the critical orbit
of the longer return. When the intersection is connected, its pullback
through the longer return stays inside the shorter filled set. A compact
test for the shorter dynamics then gives inclusion.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public lemma repeat_filled (j : x ∈ filled f U) (m : ℕ) : f^[m] x ∈ filled f U := by
  intro i
  rw [← iterate_add_apply]
  exact j _

public lemma block (s : QuadraticLike f U V) (t : Continuous f) (p : 0 < m) :
    ∃ A, IsClosed A ∧ filled (f^[m]) A = filled f U ∧ filled f U ⊆ interior A := by
  let D := U ∩ f ⁻¹' closure U
  have d : IsClosed D := (s.proper _ s.inside s.relatively_compact).isClosed
  have h : filled f U ⊆ interior D := by
    refine subset_trans ?_ (interior_maximal
      (show U ∩ f ⁻¹' U ⊆ D from inter_subset_inter_right _ (preimage_mono subset_closure))
      (s.open_source.inter (s.open_source.preimage t)))
    exact fun _ v ↦ ⟨v 0,v 1⟩
  refine ⟨stay f D m,stay_closed t d _,?_,?_⟩
  · ext z
    constructor
    · intro a i
      have k := a (i/m) (i%m) (Nat.mod_lt i p)
      rw [← iterate_mul,← iterate_add_apply,Nat.mod_add_div] at k
      exact k.1
    · intro a i j _
      rw [← iterate_mul,← iterate_add_apply]
      exact interior_subset (h (repeat_filled a _))
  refine subset_trans ?_ (interior_maximal
    (show stay f (interior D) m ⊆ stay f D m from fun _ v _ l ↦ interior_subset (v _ l))
    (stay_open t isOpen_interior m))
  exact fun _ v j _ ↦ h (repeat_filled v j)

public lemma retreat (s : QuadraticLike f U V) (t : Continuous f) (q : IsPreconnected K)
    (p : x ∈ K) (i : x ∈ filled f U) (j : MapsTo (f^[n]) K (filled f U)) :
    K ⊆ filled f U := by
  induction n with
  | zero => exact j
  | succ n ih =>
    refine ih ?_
    let B := f^[n] '' K
    have a : IsPreconnected B := q.image _ (t.iterate n).continuousOn
    have o : MapsTo f B (filled f U) := by
      rintro _ ⟨w,r,rfl⟩
      rw [← iterate_succ_apply' f n w]
      exact j r
    intro y z
    by_contra b
    obtain ⟨w,e,v,k⟩ := a _ _ s.open_source s.compact.isClosed.isOpen_compl
      (fun _ _ ↦ or_iff_not_imp_right.mpr fun l ↦ (not_not.mp l) 0)
      ⟨_,mem_image_of_mem _ p,i n⟩ ⟨_,mem_image_of_mem _ z,b⟩
    exact k (return_back v (o e))

public theorem nesting (s : QuadraticLike f U V) (t : Continuous f)
    (p : 0 < m) (j : QuadraticLike (f^[m]) P Q) (o : IsOpenMap (f^[m]))
    (e : (0:ℂ) ∈ filled f U ∩ filled (f^[m]) P)
    (a : IsPreconnected (filled f U ∩ filled (f^[m]) P)) :
    filled (f^[m]) P ⊆ filled f U := by
  let X := filled f U ∩ filled (f^[m]) P
  have x : X ⊆ Q := fun _ i ↦ j.inside (subset_closure (show _ ∈ P from i.2 0))
  have b : f^[m] 0 ∈ X := ⟨repeat_filled e.1 _,return_step e.2⟩
  have c := s.compact.inter_right j.compact.isClosed
  have r := preconnected_preimage (t.iterate m) o j.open_source
    (j.proper _ x c) a b (fun _ u _ v i l ↦ (j.critical_fiber u i).trans
      (j.critical_fiber v l).symm)
  have g := retreat (n:=m) s t r (x:=0) ⟨e.2 0,b⟩ e.1 (fun _ h ↦ h.2.1)
  obtain ⟨A,k,w,d⟩ := block s t p
  rw [← w]
  apply unique_set j (t.iterate m) o k
  · rw [w]
    exact inter_subset_right.trans d
  · rw [w]
    exact ⟨e.2,e.1⟩
  rw [w]
  exact fun _ h l ↦ g ⟨h 0,l,return_step h⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
