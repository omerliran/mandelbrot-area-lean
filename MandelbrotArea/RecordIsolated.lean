module

public import MandelbrotArea.RecordExpansion
public import MandelbrotArea.RecordControl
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
# Sign control outside intervals containing two visits to the open unit disk
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

public lemma Minimum.le_abs {w : Row c q}
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root) (a : l ≤ j) (b : j < r) :
    |mark q (i+1) t| ≤ |mark q (j+1) t| := by
  have e := p.stop
  have h := (along w u).exists.choose_spec
  by_cases y : i = j
  · rw [y]
  have o : mark q i w.record.root ≠ mark q j w.record.root := by
    rcases lt_or_gt_of_ne y with k|k
    · exact no_coincidence (at_center w.record.hit) k (b.trans s)
    exact (no_coincidence (at_center w.record.hit) k (e.trans s)).symm
  have v := preserve_order w (e.trans s) (b.trans s)
    (lt_of_le_of_ne (p.value _ a b) o) u
  rw [mark_step h (by omega : i < q-1),mark_step h (by omega : j < q-1)] at v
  exact abs_le_of_sq_le_sq (by rw [sq_abs]; linarith only [v]) (abs_nonneg _)

public theorem isolated {w : Row c q}
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root)
    (v : ∀ j, l ≤ j → j < r → j ≠ i → 1 ≤ |mark q (j+1) t|) :
    0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r := by
  have a := p.start
  have b := p.stop
  have h := (along w u).exists.choose_spec
  apply product_of_signs h (by omega)
  · exact left_expansion a (fun _ m n ↦ v _ m (by omega) n.ne)
  exact right_expansion h s b (fun j m n ↦
    ⟨p.le_abs (w := w) s u (by omega : l ≤ j) n,v _ (by omega) n m.ne'⟩)

/-- For the sign estimate only intervals with two small visits require
input. The second visit may occur on either side of the minimum. -/
public theorem recurrent {w : Row c q} (u : t ∈ Icc c w.record.root)
    (s : r < q) (p : Step (tags q w.record.root) l r)
    (b : ∀ l i j r, r < q → Minimum (tags q w.record.root) l i r →
      l ≤ j → j < r → j ≠ i → |mark q (i+1) t| ≤ |mark q (j+1) t| →
      |mark q (j+1) t| < 1 →
        0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r) :
    0 ≤ mass q t l r := by
  apply mass_nonneg (n := q-1) (by omega) p
  intro l i r a h
  have e : r < q := by have := w.pos; omega
  by_cases j : ∀ j, l ≤ j → j < r → j ≠ i → 1 ≤ |mark q (j+1) t|
  · exact isolated (w := w) h e u j
  push Not at j
  obtain ⟨j,d,f,g,k⟩ := j
  exact b _ _ _ _ e h d f g (h.le_abs (w := w) e u d f) k

end Records

end
end MandelbrotArea.Rigidity.Segment
