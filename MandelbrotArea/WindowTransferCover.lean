module

public import MandelbrotArea.WindowTransferLocate
public import MandelbrotArea.WindowTransferLift
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# A finite disk cover independent of the return period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

namespace Window
variable (u : Window m n c D L δ)
include u

public theorem at_most_one (h : 0 < m) : (inside D (mark m 1)).card ≤ 1 := by
  refine inside_unique (mark_succ_ne m 0) (fun x i y j e f => ?_) (fun x i e => ?_)
  · exact center_unique h u.op u.conn u.marked u.paths i j ((u.marked x i).zero.mp e)
      ((u.marked y j).zero.mp f)
  · have w := (u.marked x i).zero.mp e
    intro s
    apply centerDerivative_ne w (u.marked x i).1
    rw [← mark_deriv w,s,mul_zero]

public lemma limit_count (h : 0 < m) (p : i < n) (q : i*2 ≤ n) (r : n ≤ N) :
    (inside D (mark m n - mark m i)).card ≤ 2^N := by
  rw [(u.count p q).2]
  exact (mul_le_of_le_one_right (by positivity) (u.at_most_one h)).trans
    (pow_le_pow_right₀ (by decide) (by omega))

end Window

variable {W : ℕ → Set ℂ} {f : ℂ → ℂ}

/-- The time pairs whose endpoints are a factor of at least two apart. -/
@[expose] public def pairs (k N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
    (fun t => k ≤ t.1 ∧ t.2 < t.1 ∧ t.2*2 ≤ t.1)

/-- The root set in the chosen disk coordinate. -/
@[expose] public def charts (m : ℕ) (W : ℕ → Set ℂ) (f : ℂ → ℂ) (s : ℕ × ℕ) : Finset ℂ :=
  (inside (W s.1) (mark m s.1 - mark m s.2)).toFinset.image f

public lemma mem_pairs {t : ℕ × ℕ} :
    t ∈ pairs k N ↔ k ≤ t.1 ∧ t.1 ≤ N ∧ t.2 < t.1 ∧ t.2*2 ≤ t.1 := by
  simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

namespace Run
variable (r : Run m c W L δ k N)
include r

public lemma cover_size (h : 0 < m) (f : ℂ → ℂ) :
    ((pairs k N).biUnion (charts m W f)).card ≤ (pairs k N).card * 2^N := by
  refine Finset.card_biUnion_le_card_mul _ _ _ (fun t b => ?_)
  obtain ⟨s,l,p,q⟩ := mem_pairs.mp b
  exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((r.good _ s l).limit_count h p q l))

public lemma cover_maps (a : MapsTo f (closure (W k)) disk) :
    (↑((pairs k N).biUnion (charts m W f)) : Set ℂ) ⊆ disk := by
  intro y i
  obtain ⟨t,b,v⟩ := Finset.mem_biUnion.mp i
  obtain ⟨s,l,p,q⟩ := mem_pairs.mp b
  obtain ⟨z,u,rfl⟩ := Finset.mem_image.mp v
  have j := ((inside_mem ((r.good _ s l).count p q).1).mp (Multiset.mem_toFinset.mp u)).1
  exact a (subset_closure (r.nested k _ le_rfl s l j))

public theorem cover (h : 0 < m) (d : 0 < δ)
    (a : AnalyticOnNhd ℂ f (closure (W k))) (b : MapsTo f (closure (W k)) disk)
    (v : x ∈ W N) (s : k ≤ n) (t : n ≤ N) (p : i < n) (q : i*2 ≤ n)
    (e : ‖(mark m n).eval x - (mark m i).eval x‖ < δ/2) :
    ∃ y ∈ (pairs k N).biUnion (charts m W f), sep (f x) y < level (2^N) := by
  have u := r.good n s t
  have sub := closure_mono (r.nested k n le_rfl s t)
  obtain ⟨z,o,j⟩ := small_factor u.op u.bd (u.count p q).1 d
    (fun y l => by rw [eval_sub]; exact u.last i p y l) (a.mono sub)
    (b.mono sub Subset.rfl) (u.limit_count h p q t) (r.nested n N s t le_rfl v)
    (by rw [eval_sub]; exact e)
  exact ⟨f z,Finset.mem_biUnion.mpr ⟨(n,i),mem_pairs.mpr ⟨s,t,p,q⟩,
    Finset.mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr o,rfl⟩⟩,j⟩

end Run

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
