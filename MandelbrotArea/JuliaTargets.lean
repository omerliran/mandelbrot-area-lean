module

public import MandelbrotArea.JuliaReturns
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite family of target arcs for an infinite postcritical orbit

The endpoints lie in a compact set away from zero. An initial piece
of the arc persists under perturbation of the other endpoint. There
are only finitely many periodic points on a single forward orbit.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}
variable {k : ℕ}

public lemma finite_post (h : ReturnJet.finiteCritical c) : (post c).Finite :=
  h.subset (by rintro _ ⟨i,rfl⟩; exact ⟨i+1,zero_start _ _⟩)

public lemma finite_nonrecurrent (h : ReturnJet.finiteCritical c) (e : c ∉ centers) :
    Recurrence.Nonrecurrent c := by
  refine ⟨h.mem,⟨subset_closure (origin h.mem),by rw [no_interior h e]; simp⟩,?_⟩
  rw [(finite_post h).isClosed.closure_eq]
  exact fun m ↦ post_ne e m rfl

@[expose] public def forbidden (c : ℂ) :=
  {z ∈ post c | ∃ n : ℕ, 0 < n ∧ point c z n = z}

public lemma finite_forbidden (c : ℂ) : (forbidden c).Finite := by
  rcases (forbidden c).eq_empty_or_nonempty with h|⟨x,⟨i,rfl⟩,n,p,u⟩
  · rw [h]
    exact finite_empty
  have t : IsPeriodicPt (quad c) n (point c 0 (i+1)) := by
    rw [point,zero_start]
    exact u
  exact (finite_post (ReturnJet.finite_of_repeat t p)).subset (fun _ a ↦ a.1)

@[expose] public def Target (c : ℂ) (K : Set ℂ) :=
  Piece c K ∧ K.Nontrivial ∧ Disjoint K (forbidden c)

public theorem local_target (h : Recurrence.Nonrecurrent c) (m : x ∈ closure (post c)) :
    ∃ K, Target c K ∧ ∀ᶠ y in 𝓝[closure (post c)] x, K ⊆ arc c 0 y := by
  have a := h.post_boundary.trans (body_compact h.mem).isClosed.frontier_subset
  have d : x ≠ 0 := fun t ↦ h.away (t ▸ m)
  have k := span_piece h (origin h.mem) (a m)
  obtain ⟨S,l,t,b,v⟩ := k.except_one ⟨x,right _ _ _,0,left _ _ _,d⟩ h x
  obtain ⟨K,q,u,r,j⟩ := l.except t h (finite_forbidden c)
  have w := local_small h (a m) (l.compact.isClosed.isOpen_compl.mem_nhds v)
  refine ⟨K,⟨q,u,j⟩,?_⟩
  filter_upwards [w.filter_mono (nhdsWithin_mono _ a),self_mem_nhdsWithin] with y p e z f
  exact (reciprocal_cut h (origin h.mem) (a m) (a e) (fun g ↦ p g (r f))).mp (b (r f))

public theorem finite_targets (h : Recurrence.Nonrecurrent c) :
    ∃ T : Finset (Set ℂ), (∀ K ∈ T, Target c K) ∧ ∀ x ∈ post c, ∃ K ∈ T, K ⊆ arc c 0 x := by
  classical
  have a := h.post_boundary.trans (body_compact h.mem).isClosed.frontier_subset
  have k := (body_compact h.mem).of_isClosed_subset isClosed_closure a
  suffices ∃ T : Finset (Set ℂ), (∀ K ∈ T, Target c K) ∧
      ∀ x ∈ closure (post c), ∃ K ∈ T, K ⊆ arc c 0 x by
    obtain ⟨T,p,f⟩ := this
    exact ⟨T,p,fun x b ↦ f x (subset_closure b)⟩
  apply k.induction_on (p:=fun S ↦ ∃ T : Finset (Set ℂ), (∀ K ∈ T, Target c K) ∧
      ∀ x ∈ S, ∃ K ∈ T, K ⊆ arc c 0 x)
  · exact ⟨∅,by simp⟩
  · rintro _ _ a ⟨T,p,f⟩
    exact ⟨T,p,fun x b ↦ f x (a b)⟩
  · rintro _ _ ⟨T,a,f⟩ ⟨S,b,g⟩
    refine ⟨T ∪ S,fun K v ↦ (Finset.mem_union.mp v).elim (a K) (b K),?_⟩
    rintro x (m|m)
    · obtain ⟨K,p,t⟩ := f x m
      exact ⟨K,Finset.mem_union.mpr (.inl p),t⟩
    obtain ⟨K,p,t⟩ := g x m
    exact ⟨K,Finset.mem_union.mpr (.inr p),t⟩
  intro x m
  obtain ⟨K,p,f⟩ := local_target h m
  exact ⟨_,f,{K},by simpa using p,fun _ t ↦ ⟨K,Finset.mem_singleton_self _,t⟩⟩

end
end MandelbrotArea.Periods.Renorm.Julia
