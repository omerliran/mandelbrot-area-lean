module

public import MandelbrotArea.RescaleTurn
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
# An immediate predecessor for every significant logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- Consecutive large slopes. The intervening logarithms are flat to
the precision of the whole window. -/
public structure Step (L : ℕ → ℂ → ℂ) (ε : ℝ) (i j : ℕ) : Prop where
  lt : i < j
  ratio : |2*slope L i - slope L j| ≤ 3*ε
  between : ∀ k, i < k → k < j → slope L k ≤ ε

namespace Window
variable (h : Window c n w v L R ε)
include h

public theorem previous (l : j < n) (e : 12*ε ≤ slope L j) (b : 12*π < R*slope L j) :
    ∃ i, Step L ε i j ∧ slope L j ≤ 3*slope L i := by
  obtain ⟨k,u,t⟩ := h.turn l (by linarith only [e,h.error]) (by linarith only [b,Real.pi_pos])
  let S := (Finset.range j).filter fun i ↦ slope L j ≤ 2 * slope L i + 3*ε
  have m : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u,t⟩⟩
  let i := S.max' m
  obtain ⟨p,v⟩ := Finset.mem_filter.mp (show i ∈ S from S.max'_mem m)
  have a := Finset.mem_range.mp p
  have g : slope L j ≤ 3*slope L i := by linarith only [v,e,h.error]
  refine ⟨i,⟨a,abs_le.mpr ⟨by linarith only [v],?_⟩,?_⟩,g⟩
  · have q := h.doubling a l (by linarith only [v,e,h.error]) (by
      linarith only [b,mul_le_mul_of_nonneg_left g h.radius.le])
    rcases q with u|u <;> linarith only [u,e,h.error]
  intro z f r
  have q := h.doubling f (r.trans l) (by linarith only [v,e,h.error]) (by
    linarith only [b,mul_le_mul_of_nonneg_left g h.radius.le])
  refine q.resolve_right fun d ↦ ?_
  have s : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r,by
    linarith only [d,v,e,h.error]⟩
  exact f.not_ge (Finset.le_max' S z s)

public lemma advance (u : Step L ε i j) (k : j < n)
    (d : i < m) (q : m < j) (p : z ∈ ball 0 R) :
    ‖L m z‖ ≤ 2*ε*‖z‖ := by
  have v := h.proximity (q.trans k) p
  linarith only [(abs_le.mp v).2,mul_le_mul_of_nonneg_right (u.between _ d q) (norm_nonneg z)]

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
