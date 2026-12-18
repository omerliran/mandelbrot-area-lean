module

public import MandelbrotArea.RescaleProjection
public import MandelbrotArea.RescaleSubharmonic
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# A polynomial that separates the center from the outer boundary
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Surgery.Barrier hiding shift
open Surgery.Barrier renaming shift → moved

public structure Obstacle (c : ℂ) (S : Set ℂ) (r : ℝ) (g : ℂ → ℂ) (n : ℕ) : Prop where
  count : 0 < n
  ana : AnalyticOnNhd ℂ g univ
  off : ∀ z ∈ S, g z ≠ 0
  low : ‖g c‖ ≤ (r*6)^n
  floor : ∀ z ∈ S, (r/4)^n ≤ ‖g z‖
  edge : ∀ z ∈ S, dist z c = 1 → (1/2:ℝ)^n ≤ ‖g z‖

public theorem obstacle (a : AnalyticOnNhd ℂ f univ) (h : c ∈ small f c)
    (p : 0 < r) (v : dist x c ≤ r) (t : 2 ≤ ‖deriv f x‖) :
    ∃ g n, Obstacle c (small f c) r g n := by
  obtain ⟨Q,b⟩ := projection a p v t
  obtain ⟨ε,k,l,j⟩ := avoid a h (Q:=Q) (fun m u ↦ (b m u).2)
  obtain ⟨n,o⟩ := (power (by norm_num : (1:ℝ)<2) k).exists
  obtain ⟨Z,w⟩ := nodes n (by norm_num : (-1:ℝ)<0) zero_lt_one
  have e (m) (u : 1 < m) := (b m u).1
  have d (z) (u : z ∈ small f c) (i : 0 < dist z c) :
      (dist z c/2)^(2^n) ≤ ‖moved Z Q z‖ :=
    outer_lower w e k l (fun _ m ↦ (j _ m z u).2) o i
  refine ⟨moved Z Q,2^n,by positivity,fun z _ ↦ Surgery.Barrier.analytic Z Q z,
    fun z y ↦ shift_ne (fun u i ↦ dist_pos.mp (j u (w.large u i) z y).1),
    node_at_center p w e,?_,?_⟩
  · intro z u
    rcases le_or_gt (dist z c) (r/2) with y|y
    · have F := close_lower p e w.large y
      rw [w.count] at F
      exact (pow_le_pow_left₀ (by positivity) (by linarith only [p] : r/4 ≤ r/2) _).trans F
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [y] : r/4 ≤ dist z c/2) _).trans
      (d z u (by linarith only [y,p]))
  intro z u i
  simpa only [i] using d z u (by rw [i];norm_num)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
