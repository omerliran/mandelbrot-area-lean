module

public import MandelbrotArea.FatouReturn
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict repulsion puts the critical point on the Julia set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- Points outside a fixed interior component cannot be connected to
the component through the complement of the Julia set. -/
public lemma crosses (p : c ∈ interior (body c)) (k : IsPreconnected S)
    (g : c ∈ S) (v : x ∈ S) (d : x ∉ connectedComponentIn (interior (body c)) c) :
    (S ∩ frontier (body c)).Nonempty := by
  by_contra y
  have t : S ⊆ interior (body c) := by
    intro z w
    by_contra h
    have l : S ⊆ interior (body c) ∪ (closure (body c))ᶜ := by
      intro z e
      exact or_iff_not_imp_left.mpr fun u m ↦ y ⟨z,e,m,u⟩
    obtain ⟨a,_,b,f⟩ := k _ _ isOpen_interior isClosed_closure.isOpen_compl l ⟨c,g,p⟩
      ⟨z,w,(l w).resolve_left h⟩
    exact f (subset_closure (interior_subset b))
  exact d (k.subset_connectedComponentIn g t v)

/-- The uniform one-passage construction only needs separation by
an interior component. The return times need no common itinerary. -/
public theorem shield_of_separation (a : c ∈ M) (p : c ∈ interior (body c))
    (d : ∀ i, critical (i+1) c ∉ connectedComponentIn (interior (body c)) c) :
    ∃ U, Shield c U := by
  obtain ⟨I,b⟩ := net
  obtain ⟨r,h,l⟩ := Metric.isOpen_iff.mp isOpen_interior.connectedComponentIn _
    (mem_connectedComponentIn p)
  obtain ⟨U,o,w,s⟩ := shelter_all a (by positivity : 0 < r/(2*10^I.card))
  have e : Obstruction c U I.card := by
    intro n S k g i t
    obtain ⟨x,m,j⟩ := crosses p k g t (d i)
    obtain ⟨z,v,u⟩ := s x j
    refine ⟨z,u n,?_⟩
    have y : r ≤ dist (critical (i+1) c) c := le_of_not_gt (fun q ↦ d i (l (mem_ball.mpr q)))
    have f := (lt_div_iff₀ (by positivity)).mp (mem_ball.mp v)
    rw [dist_comm z x] at f
    by_contra! q
    linarith only [dist_triangle_right (critical (i+1) c) c z,y,f,q _ g x m,q _ t x m]
  have f := uniform b e
  refine ⟨U,a,o,w,f,fun n y r g k j l i v ↦ ?_⟩
  have D : IsPreconnected (g '' disk) :=
    (convex_ball _ _).isPreconnected.image g j.ana.continuousOn
  obtain ⟨_,t,_,v₁,_,v₂,q⟩ := e n _ D l i v
  exact q.not_ge (comparison b (f n) k j t v₁ v₂)

/-- Critical value in the bounded-orbit interior implies a return to
its own component. -/
public theorem must_return (a : c ∈ M) (v : (0:ℂ) ∈ interior (body c)) :
    ∃ i : ℕ, critical (i+1) c ∈ connectedComponentIn (interior (body c)) c := by
  by_contra! h
  have p : c ∈ interior (body c) := by simpa [point,quad] using interior_forward v 1
  obtain ⟨_,b⟩ := shield_of_separation a p h
  exact b.origin.2 v

/-- All cycles repelling suffices. No recurrence hypothesis,
renormalization, or classification of Fatou domains is required. -/
public theorem on_julia (a : c ∈ M) (u : Repelling c) :
    (0:ℂ) ∈ frontier (body c) := by
  refine ⟨subset_closure (Julia.origin a),fun t ↦ ?_⟩
  obtain ⟨i,l⟩ := must_return a t
  have p : c ∈ interior (body c) := by simpa [point,quad] using interior_forward t 1
  rw [critical_eq] at l
  exact no_piece a u p (Nat.succ_pos _) l

public theorem nonrecurrent (a : c ∈ M) (u : Repelling c) (d : (0:ℂ) ∉ closure (post c)) :
    Nonrecurrent c := ⟨a,on_julia a u,d⟩

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
