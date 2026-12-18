module

public import MandelbrotArea.RecordRight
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
# Restriction of the real tests to multiple visits to the central interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

public theorem simple {w : Row c q} (a : 4 < q)
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root)
    (v : ∀ j, l < j → j ≤ i → 3/8 ≤ |mark q j t|)
    (b : Spaced q t i r ∨ Check q t i r) :
    0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r := by
  have e := p.stop
  refine product_of_signs (along w u).exists.choose_spec (by omega)
    (left_sign (w := w) a p s u v) ?_
  rcases b with d|d
  · exact spaced_right (w := w) a p s u d
  exact right_sign (w := w) a p s u d

/-- All noncentral entries can approach three eighths. No lower bound at
all is imposed on the mark at the minimum. -/
public theorem single {w : Row c q} (a : 4 < q)
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root)
    (v : ∀ j, l ≤ j → j < r → j ≠ i → 3/8 ≤ |mark q (j+1) t|) :
    0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r := by
  have o := p.start
  have e := p.stop
  refine simple (w := w) a p s u ?_ (Or.inl ?_)
  · intro j d k
    have g := v (j-1) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at g
  intro j d f _ _ _
  exact v (j+2) (by omega) f (by omega)

@[expose] public def Multiple (q : ℕ) (t : ℝ) (l i r : ℕ) :=
  ∃ j, l ≤ j ∧ j < r ∧ j ≠ i ∧
    |mark q (i+1) t| ≤ |mark q (j+1) t| ∧ |mark q (j+1) t| < 3/8

public lemma remaining {w : Row c q} (a : 4 < q)
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root)
    (b : Multiple q t l i r →
      0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r) :
    0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r := by
  by_cases k : Multiple q t l i r
  · exact b k
  exact single (w := w) a p s u fun j d f g ↦ le_of_not_gt fun v ↦
    k ⟨j,d,f,g,p.le_abs (w := w) s u d f,v⟩

/-- The first hypothesis only concerns sections with two or more
visits to the open interval of radius three eighths. -/
public structure Central (w : Row c q) (t A B : ℝ) : Prop where
  many : ∀ l i r, r < q → Minimum (tags q w.record.root) l i r → Multiple q t l i r →
      0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r
  localBound : ∀ l r, r < q → Step (tags q w.record.root) l r →
      0 < D q (q-1) t * prefixD q (q-1) t →
      |moment q t l r| ≤ A * |prefixD q r t| * mass q t l r
  endBound : ∀ r, 0 < r → r < q → Low (tags q w.record.root) r →
      0 < D q (q-1) t * prefixD q (q-1) t →
      |prefixD q r t| ≤ B * |prefixD q (q-1) t|

public theorem central_coverage (p : ∃ᶠ q in atTop, ∃ w : Row c q, ∀ t ∈ Ioo c w.record.root,
    ∃ A B : ℝ, 0 ≤ A ∧ A*B ≤ 2 ∧ Central w t A B) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  apply coverage
  apply frequently_atTop.mpr
  intro n
  obtain ⟨q,d,w,f⟩ := frequently_atTop.mp p (n+5)
  refine ⟨q,by omega,w,?_⟩
  intro t u
  obtain ⟨A,B,a,b,v⟩ := f t u
  exact ⟨A,B,a,b,fun _ _ _ s h ↦ remaining (w := w) (by omega) h s
    (Ioo_subset_Icc_self u) (v.many _ _ _ s h),v.localBound,v.endBound⟩

end Records

end
end MandelbrotArea.Rigidity.Segment
