module

public import MandelbrotArea.InvariantInterior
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
# An isolated backward invariant part of a connected compactum

Let X be the points in K remaining in a closed test set A, with X
in its interior. If X contains all its preimages from K, uniform
inverse lifting away from X implies X = K as soon as X is nonempty.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

@[expose] public def stay (f : ℂ → ℂ) (A : Set ℂ) (n : ℕ) :=
  {x | ∀ i : ℕ, i < n → f^[i] x ∈ A}

public lemma stay_succ : stay f A (n+1) = A ∩ f ⁻¹' stay f A n := by
  ext z
  refine ⟨fun h ↦ ⟨h 0 (Nat.succ_pos _),fun i t ↦ h (i+1) (by omega)⟩,?_⟩
  rintro ⟨s,p⟩ (_|i) l
  · exact s
  exact (show f z ∈ stay f A n from p) i (by omega)

public lemma stay_closed (t : Continuous f) (a : IsClosed A) (n : ℕ) :
    IsClosed (stay f A n) := by
  induction n with
  | zero => simp [stay]
  | succ n h => rw [stay_succ]; exact a.inter (h.preimage t)

public lemma stay_open (t : Continuous f) (a : IsOpen A) (n : ℕ) :
    IsOpen (stay f A n) := by
  induction n with
  | zero => simp [stay]
  | succ n h => rw [stay_succ]; exact a.inter (h.preimage t)

public lemma backward_step (k : IsCompact K) (t : Continuous f) (a : IsClosed A)
    (m : ∀ z ∈ K, f z ∈ filled f A → z ∈ interior A) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ K, f z ∈ stay f A N → z ∈ interior A := by
  let D (n) := (K \ interior A) ∩ f ⁻¹' stay f A (n+1)
  have b (n) : IsCompact (D n) :=
    (k.diff isOpen_interior).inter_right ((stay_closed t a _).preimage t)
  have r (i) : D (i+1) ⊆ D i :=
    fun _ u ↦ ⟨u.1,fun n v ↦ u.2 n (by omega)⟩
  by_contra! h
  have e (n) : (D n).Nonempty := by
    obtain ⟨x,u,v,g⟩ := h (n+1) (Nat.succ_pos _)
    exact ⟨x,⟨u,g⟩,v⟩
  obtain ⟨z,q⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    D r e (b 0) (fun n ↦ (b n).isClosed)
  have s := mem_iInter.mp q
  exact (s 0).1.2 (m _ (s 0).1.1 (fun n ↦ (s n).2 _ (Nat.lt_succ_self n)))

public theorem isolated (k : IsCompact K) (h : IsPreconnected K) (t : Continuous f)
    (v : MapsTo f K K) (a : IsClosed A) (u : K ∩ filled f A ⊆ interior A)
    (e : (K ∩ filled f A).Nonempty)
    (b : ∀ z ∈ K, f z ∈ filled f A → z ∈ filled f A)
    (l : ∀ z ∈ K, z ∉ filled f A → Lifts f K z) : K ⊆ filled f A := by
  obtain ⟨N,p,r⟩ := backward_step k t a (fun z m y ↦ u ⟨m,b z m y⟩)
  let D := K \ stay f (interior A) N
  have w (z : ℂ) (m : z ∈ K) (i : ℕ) (y : f^[i] z ∈ stay f A N) :
      z ∈ stay f A N ∧ z ∈ stay f (interior A) i := by
    induction i generalizing z with
    | zero => exact ⟨y,fun _ j ↦ (Nat.not_lt_zero _ j).elim⟩
    | succ i ih =>
      obtain ⟨q,j⟩ := ih _ (v m) y
      have o := r z m q
      rw [stay_succ (n:=i)]
      refine ⟨?_,o,j⟩
      rintro (_|n) d
      · exact interior_subset o
      exact q _ (by omega)
  have d (z : ℂ) (m : z ∈ K) (j : z ∈ filled f A) : z ∉ D := by
    intro z'
    exact z'.2 fun i _ ↦ u ⟨v.iterate i m,fun n ↦ by rw [← iterate_add_apply]; exact j _⟩
  have g : MapsTo f D D := by
    rintro z ⟨q,j⟩
    refine ⟨v q,fun s ↦ j ?_⟩
    rintro (_|i) hi
    · exact r _ q (fun i l ↦ interior_subset (s i l))
    exact s i (by omega)
  have empty : ¬ D.Nonempty := by
    intro F
    have q : K ⊆ D := invariant (k.diff (stay_open t isOpen_interior N)) sdiff_subset g
      (stay_closed t a N).isOpen_compl (m:=N) (by
        rintro _ ⟨z,i,rfl⟩ j
        exact i.2 (w z i.1 N j).2)
      (by rintro z ⟨m,j⟩; exact ⟨m,fun y ↦ j fun i a ↦ interior_subset (y i a)⟩)
      t (fun z j ↦ l z j.1 fun a ↦ d z j.1 a j) h F
    exact d _ e.choose_spec.1 e.choose_spec.2 (q e.choose_spec.1)
  intro z m n
  have j := v.iterate n m
  have s : f^[n] z ∈ stay f (interior A) N := by_contra fun y ↦ empty ⟨_,j,y⟩
  exact interior_subset (s 0 p)

end
end MandelbrotArea.Periods.Renorm.Envelope
