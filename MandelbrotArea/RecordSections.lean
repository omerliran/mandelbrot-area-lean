module

public import MandelbrotArea.MarkOrder
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An interval decomposition at successive strict minima
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

/-- A strict minimum of the prefix ending at i. -/
@[expose] public def Low (X : ℕ → ℝ) (i : ℕ) := ∀ j < i, X i < X j

/-- The endpoints are consecutive strict minima. -/
public structure Step (X : ℕ → ℝ) (l r : ℕ) : Prop where
  lt : l < r
  left : Low X l
  right : Low X r
  gap : ∀ i, l < i → i < r → X l ≤ X i

public lemma previous (h : Low X r) (p : 0 < r) :
    ∃ l, Step X l r := by
  classical
  have e : (Finset.range r).Nonempty := ⟨0,Finset.mem_range.mpr p⟩
  obtain ⟨j,a,m⟩ := Finset.exists_min_image _ X e
  have b : ∃ i, i < r ∧ X i = X j := ⟨j,Finset.mem_range.mp a,rfl⟩
  let l := Nat.find b
  obtain ⟨d,v⟩ := Nat.find_spec b
  refine ⟨l,d,?_,h,fun i _ s ↦ v.le.trans (m _ (Finset.mem_range.mpr s))⟩
  intro i u
  have i' := u.trans d
  have t := m _ (Finset.mem_range.mpr i')
  rw [v]
  exact t.lt_of_ne fun q ↦ Nat.find_min b u ⟨i',q.symm⟩

public theorem pieces {Y : ℕ → ℝ} (h : Low X r)
    (u : ∀ l i, i ≤ r → Step X l i → Y l ≤ Y i) :
    Y 0 ≤ Y r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r.eq_zero_or_pos with rfl|d
    · exact le_rfl
    obtain ⟨l,k⟩ := previous h d
    exact (ih l k.lt k.left (fun j i t ↦ u j i (t.trans k.lt.le))).trans (u l _ le_rfl k)

@[expose] public def tags (q : ℕ) (t : ℝ) (i : ℕ) := mark q i t

public lemma end_low (w : Row c q) (h : t ∈ Icc c w.record.root) :
    Low (tags q t) (q-1) := fun _ j ↦ least_mark w j h

public lemma fixed_step (w : Row c q) (s : r < q)
    (h : Step (tags q w.record.root) l r) (u : t ∈ Icc c w.record.root) :
    Step (tags q t) l r := by
  refine ⟨h.lt,fun j d ↦ preserve_order w (h.lt.trans s) (d.trans (h.lt.trans s)) (h.left _ d) u,
    fun j d ↦ preserve_order w s (d.trans s) (h.right _ d) u,?_⟩
  intro i a b
  have k := (h.gap i a b).lt_of_ne (no_coincidence (at_center w.record.hit) a (b.trans s))
  exact (preserve_order w (h.lt.trans s) (b.trans s) k u).le

end Records

end
end MandelbrotArea.Rigidity.Segment
