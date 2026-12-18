module

public import MandelbrotArea.RescaleSparse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A zero-free annulus about the critical value using radii from its own orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

variable {H : ℝ}
namespace Transported
variable (h : Transported c w n H)
include h

public lemma farther (k : 1 ≤ K) (p : i+1+q < n) (z : (quad c)^[q] y = 0)
    (v : price H K * sqsize c w i < dist y c) :
    K * sqsize c c i < dist y c :=
  lt_of_not_ge fun e ↦ v.not_ge ((h K k i q p y z).lower e)

public lemma closer (k : 1 ≤ K) (p : i+1+q < n) (z : (quad c)^[q] y = 0)
    (v : price H K * dist y c < sqsize c w i) :
    K * dist y c < sqsize c c i :=
  lt_of_not_ge fun e ↦ v.not_ge ((h K k i q p y z).upper e)

public theorem omits (k : 1 ≤ K) (b : price H K ≤ B)
    (a : Jump c w n B i j) (p : i+1+q < n)
    (e : sqsize c c i ≤ K * dist y c) (u : dist y c ≤ K * sqsize c c i) :
    (quad c)^[q] y ≠ 0 := by
  intro z
  apply a.omits q p y _ _ z
  · exact ((h K k i q p y z).upper e).trans (mul_le_mul_of_nonneg_right b dist_nonneg)
  exact ((h K k i q p y z).lower u).trans
    (mul_le_mul_of_nonneg_right b a.scale.positive.le)

public theorem inner (k : 1 ≤ K) (b : price H K < B)
    (a : Jump c w n B i j) :
    ∃ y, (quad c)^[gap i j] y = 0 ∧ K * dist y c < sqsize c c i ∧
    ∀ q ≤ gap i j, ∀ z, (quad c)^[q] z = 0 → dist z c < K*sqsize c c i →
      q = gap i j ∧ z = y := by
  obtain ⟨y,z,v⟩ := a.scale.zero
  have m : i+1+gap i j = j := by unfold gap; have := a.lt; omega
  have d := h.closer k (m.trans_lt a.stop) z
    ((mul_le_mul_of_nonneg_right b.le dist_nonneg).trans_lt v)
  have T : ∀ y, K*dist y c < sqsize c c i → dist y c < K*sqsize c c i := by
    intro y f
    have nn := dist_nonneg (x:=y) (y:=c)
    have u : 0 ≤ sqsize c c i := sq_nonneg _
    linarith only [f,mul_le_mul_of_nonneg_right k nn,mul_le_mul_of_nonneg_right k u,nn]
  refine ⟨y,z,d,?_⟩
  intro q l x e t
  have g : i+1+q < n := by have := a.stop; omega
  have L (q) (r : i+1+q < n) (u) (f : (quad c)^[q] u = 0)
      (l : dist u c < K*sqsize c c i) : u ∈ ball c (B*sqsize c w i) :=
    mem_ball.mpr (((h K k _ _ r _ f).lower l.le).trans_lt
      (mul_lt_mul_of_pos_right b a.scale.positive))
  have R := L q g x e t
  rcases l.eq_or_lt with l|l
  · subst q
    exact ⟨rfl,a.scale.univalent R (L _ (m.trans_lt a.stop) _ z (T y d)) (e.trans z.symm)⟩
  exact (a.scale.early_free l R e).elim

end Transported

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
