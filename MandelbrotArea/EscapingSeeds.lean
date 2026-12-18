module

public import MandelbrotArea.EscapingRegions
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A fixed finite set of escaping seeds

For each permissible conformal map the chosen images of the seeds
belong to distinct complementary regions. The pool itself is independent
of the map, and hence of the pullback depth.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {Y : ι → Set ℂ} {H J : ι → ℂ}

public theorem Distinct.replace (k : Distinct D H) (q : ∀ i, J i ∈ connectedComponentIn D (H i)) :
    Distinct D J := by
  intro i j d U h a r t
  have l : IsPreconnected (connectedComponentIn D (H i) ∪ U) :=
    isPreconnected_connectedComponentIn.union _ (q i) r a
  have y := l.union _ (show J j ∈ connectedComponentIn D (H i) ∪ U from .inr t)
    (q j) isPreconnected_connectedComponentIn
  exact k i j d _ (union_subset (union_subset (connectedComponentIn_subset _ _) h)
    (connectedComponentIn_subset _ _)) y
    (.inl (.inl (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,q i⟩))))
    (.inr (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,q j⟩)))

public lemma Preserves.component (h : Preserves Y p R g) (t : x ∈ outside Y p R)
    (u : y ∈ connectedComponentIn (outside Y p R) x) :
    g y ∈ connectedComponentIn (outside Y p R) (g x) := by
  have d := connectedComponentIn_subset (outside Y p R) x
  have k := isPreconnected_connectedComponentIn (F:=outside Y p R) (x:=x)
  have q := k.image g (h.analytic.continuousOn.mono (d.trans sdiff_subset))
  exact q.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn t))
    (image_subset_iff.mpr (h.out.mono d Subset.rfl)) (mem_image_of_mem _ u)

public theorem Arms.seeds [Fintype ι] [Nonempty ι] (s : Arms Y p R) (k : c ∈ M)
    (b : Envelope.Family (Julia.body c) (⋃ i, Y i)) (v : p ∉ interior (Julia.body c)) :
    ∃ W : Set ℂ, W.Finite ∧ W ⊆ ball p R \ Julia.body c ∧ ∀ g, Preserves Y p R g →
      ∃ H : ι → ℂ, (∀ i, H i ∈ W) ∧ Distinct (outside Y p R) (g ∘ H) := by
  classical
  obtain ⟨z,u,l⟩ := not_subset.mp (show ¬ ball p R ⊆ Julia.body c from
    fun a ↦ v (interior_maximal a isOpen_ball (mem_ball_self s.pos)))
  have d := mem_iUnion.mpr ⟨Classical.arbitrary ι,s.center _⟩
  obtain ⟨T,h,o,m⟩ := s.separate (show z ∈ outside Y p R from ⟨u,fun t ↦ l (b.sub t)⟩)
  choose! a j y using fun x (q : x ∈ T) ↦ escapes k b s.pos d (o q)
  refine ⟨a '' T,h.image _,?_,fun g t ↦ ?_⟩
  · rintro _ ⟨x,q,rfl⟩
    exact ⟨(connectedComponentIn_subset _ _ (j x q)).1,y _ q⟩
  obtain ⟨H,r,w⟩ := m g t
  exact ⟨a ∘ H,fun i ↦ mem_image_of_mem _ (r i),w.replace fun i ↦
    t.component (o (r i)) (j _ (r i))⟩

end
end MandelbrotArea.Periods.Renorm.Separation
