module

public import MandelbrotArea.RecordLeft
public import MandelbrotArea.RecordCap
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
# Sign of the right factor with exceptions only after a particular sign change
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

/-- Sufficient separation after a change from a nonnegative to a negative
mark. Even there no separation is needed when the next sum is nonnegative. -/
@[expose] public def Spaced (q : ℕ) (t : ℝ) (i r : ℕ) :=
  ∀ j, i ≤ j → j+2 < r → 0 ≤ mark q (j+1) t → mark q (j+2) t < 0 →
    turn q t (j+1) r < 0 → 3/8 ≤ |mark q (j+3) t|

public lemma Spaced.next (b : Spaced q t i r) (h : Shadow t q z) (s : r < q)
    (m : i+1 < r) (a : 0 ≤ mark q (i+1) t) (y : mark q (i+2) t < 0)
    (v : turn q t (i+1) r < 0) :
    i+2 < r ∧ (3/8)^2 ≤ -t + mark q (i+2) t := by
  have d : i+2 < r := by
    by_contra! l
    rw [show r = i+1+1 by omega,turn_one h (by omega)] at v
    norm_num at v
  refine ⟨d,?_⟩
  have e := b i le_rfl d a y v
  rw [mark_step h (by omega : i+2 < q-1)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/8) e 2,
    sq_abs (mark q (i+3) t)]

public theorem turn_cap {i : ℕ} (h : Shadow t q z) (p : 11/8 ≤ -t) (d : -t ≤ 2)
    (s : r < q) (e : i < r) (b : Spaced q t i r) :
    Cap (-t) (mark q (i+1) t) (turn q t i r) := by
  by_cases m : i+1 < r
  · rw [turn_step h s m]
    have v := turn_cap h p d s m (fun j l ↦ b j (by omega))
    exact Cap.prev p d (by linarith only [mark_step h (by omega : i+1 < q-1)])
      (abs_le.mp (mark_bound h d (by omega : i+1 < q))).2 (mark_ne h (by omega : i+1 < q-1))
      v (fun a y k ↦ (b.next h s m a y k).2)
  rw [show r = i+1 by omega,turn_one h (by omega)]
  exact Cap.one p _
termination_by r-i
decreasing_by omega

public theorem spaced_right {w : Row c q} (a : 4 < q)
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root) (b : Spaced q t i r) :
    0 ≤ total (reverse q t) i r * reverse q t i := by
  have h := (along w u).exists.choose_spec
  have k := parameter w a u
  have d := lower_parameter w u
  have e := p.stop
  have v : 0 ≤ turn q t i r := by
    by_cases m : i+1 < r
    · have g : mark q (i+2) t^2 = -t+mark q (i+1) t := by
        linarith only [mark_step h (by omega : i+1 < q-1)]
      rcases le_or_gt 0 (mark q (i+1) t) with x|x
      · rw [turn_step h s m]
        apply Cap.pivot (turn_cap h k d s m (fun j l ↦ b j (by omega))) k
          (abs_le.mp (mark_bound h d (by omega))).2 g x
        intro y f
        obtain ⟨j,o⟩ := b.next h s m x y f
        have r := sq_le_sq.mpr (p.le_abs (w := w) s u (by have := p.start;omega) j)
        rw [mark_step h (by omega : i+2 < q-1)]
        rw [mark_step h (by omega : i+2 < q-1)] at o
        exact ⟨o,by linarith only [r]⟩
      exact Region.min k ((turn_cap h k d s e b).negative x) g
        (p.le_abs (w := w) s u (p.start.trans (Nat.le_succ i)) m) (mark_ne h (by omega))
    rw [show r = i+1 by omega,turn_one h (by omega)]
    exact zero_le_one
  rw [turn,div_nonneg_iff] at v
  rcases v with ⟨g,f⟩|⟨g,f⟩
  · exact mul_nonneg g f
  exact mul_nonneg_of_nonpos_of_nonpos g f

end Records

end
end MandelbrotArea.Rigidity.Segment
