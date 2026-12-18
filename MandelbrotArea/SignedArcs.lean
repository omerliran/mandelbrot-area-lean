module

public import MandelbrotArea.NearbySigns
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
# Continuous transport along an arc

The normalized square root follows the prescribed sign at p, because
near any point along the arc the wrong sign is excluded by continuity.
The arc need not be simple.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


public lemma signed_arc {T : Type} [TopologicalSpace T] {L : Set T} {u v : T}
    {w : T → ℂ × ℂ} (s : IsPreconnected L) (t : ContinuousOn w L)
    (k : IsCompact A) (m : b ∈ A) (d : p ∈ A) (l : ∀ z ∈ L, (w z).1 ∉ A)
    (q : ∀ z ∈ L, (w z).2^2 = factor b (w z).1 p) (a : u ∈ L) (h : v ∈ L) :
    Signed A p b (w u) (w v) := by
  refine s.induction₂' (fun x y ↦ Signed A p b (w x) (w y)) ?_
    (fun _ _ _ _ _ _ x y ↦ x.trans y) a h
  intro x i
  have j : (w x).2 ≠ 0 := fun e ↦ nonzero (l x i) m d (by rw [← q _ i,e]; simp)
  have H := (localRoot_cont m (l x i) d).comp (t.fst x i)
  have B : Tendsto (fun y ↦ localRoot b (w x).1 (w y).1 p * (w x).2 + (w y).2)
      (𝓝[L] x) (𝓝 (1 * (w x).2 + (w x).2)) :=
    (H.mul_const _).add (t.snd x i)
  have E : 1 * (w x).2 + (w x).2 ≠ 0 := by rw [one_mul,← two_mul]; exact mul_ne_zero two_ne_zero j
  filter_upwards [self_mem_nhdsWithin,(t.fst x i).eventually (small k m (l x i)),
      B.eventually_ne E] with y g r z
  have R : Signed A p b (w x) (w y) := by
    refine ⟨_,r,?_⟩
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ ?_).resolve_right
    · intro e
      exact z (eq_neg_iff_add_eq_zero.mp e)
    rw [mul_pow,q _ i,q _ g,r.eqn _ d]
  exact ⟨R,R.symm m d (l _ g)⟩

public structure Bridges (X : ι → Set ℂ) (p b : ℂ) : Prop where
  compact : ∀ i, IsCompact (X i)
  conn : ∀ i, IsPreconnected (X i)
  near : ∀ i, p ∈ X i
  far : ∀ i, b ∈ X i

@[expose] public def Node (V : Set ℂ) (p b : ℂ) :=
  {w : ℂ × ℂ // w.1 ∈ V ∧ w.2^2 = factor b w.1 p}

@[expose] public def reverse (x : Node V p b) : Node V p b :=
  ⟨change x.val,x.property.1,by simpa [change] using x.property.2⟩

public lemma double : Involutive (reverse (V:=V) (p:=p) (b:=b)) := by
  rintro ⟨⟨u,v⟩,h⟩
  apply Subtype.ext
  simp [reverse,change]

namespace Bridges
variable {X : ι → Set ℂ} (h : Bridges X p b) (v : ∀ i, Disjoint V (X i))

@[expose] public def label (h : Bridges X p b) (v : ∀ i, Disjoint V (X i)) :
    Marking ι (Node V p b) where
  flip := reverse
  rel i u w := Signed (X i) p b u.val w.val
  eqv i := ⟨fun x ↦ Signed.refl _ _ _ _,
    fun {u w} g ↦ g.symm (h.far i) (h.near i) (disjoint_left.mp (v i) w.property.1),
    fun g l ↦ g.trans l⟩
  turn _ _ _ g := g.turn
  separate i u := by
    have z := disjoint_left.mp (v i) u.property.1
    apply Signed.distinct (h.far i) (h.near i) z (h.conn i)
    intro e
    exact nonzero z (h.far i) (h.near i) (by rw [← u.property.2,e]; simp)

end Bridges

end
end MandelbrotArea.Periods.Renorm.Separation
