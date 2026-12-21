module

public import MandelbrotArea.FaberPullDensityMotion
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A fixed complementary disk excludes nearby good terminal points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods (ThickAt thick_ae)
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- A fixed omitted disk precludes late full inverse branches ending near its center. -/
public theorem avoid (a : c ∈ M) (e : x ∈ body c) (u : x ∉ interior (body c))
    (t : ThickAt (body c) x) (b : R ≤ 1)
    (d : 0 < r) (l : r ≤ R/2) (q : ball z r ⊆ (body c)ᶜ) :
    ∀ᶠ n in atTop, Good c n x R → R/2 ≤ dist z ((quad c)^[n] x) := by
  have p : 0 < R := by linarith only [d,l]
  obtain ⟨K,v⟩ := exists_nat_gt (32 * R / r)
  have j : 0 < (K:ℝ) := (by positivity : 0 < 32*R/r).trans v
  have y := (div_lt_iff₀ d).mp v
  obtain ⟨δ,g,m⟩ := t K
  filter_upwards [shrink a e u b (by positivity : 0 < (K:ℝ)*δ/2)] with n h f
  by_contra! i
  obtain ⟨G,B,w⟩ := f
  obtain ⟨s,j'⟩ := relative_hole B i d l y q
  have k := (B.movement i).1
  rw [w] at k s
  have distpos : 0 < dist x (G z) := by
    apply dist_pos.mpr
    intro eq
    apply q (mem_ball_self d)
    have o : z ∈ ball ((quad c)^[n] x) R := mem_ball.mpr (by linarith only [i,p])
    have z' := (B.right _ o).symm
    rw [← eq] at z'
    exact z'.symm ▸ (show (quad c)^[n] x ∈ body c from forward e n)
  have small : dist x (G z) / K ≤ δ := by
    rw [div_le_iff₀ j]
    linarith only [k,h _ B w]
  obtain ⟨b',a',m'⟩ := m _ (div_pos distpos j) small (G z) (mul_div_cancel₀ _ j.ne').symm.le
  exact j' (mem_ball.mpr (m'.trans_lt s)) a'
end
end MandelbrotArea.Faber.Pull
