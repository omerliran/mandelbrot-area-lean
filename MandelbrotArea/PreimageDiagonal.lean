module

public import MandelbrotArea.PreimageTargets
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Any nearby second center requires a different branch, and its initial preimage must be nearby too.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

namespace Nearest
variable (found : Nearest a n r) (s : Anchor a R n g)
    (high : gapCost 4096 < R*‖centerDerivative a n‖)
include found s high

public theorem unique (e : g b = b) (d : 10^99*dist b a < R) : a = b := by
  have m : ball a (R/10^99) ⊆ ball a (band R) := by
    apply ball_subset_ball
    unfold band safe
    linarith only [s.pos]
  have y := m.trans ((ball_subset_ball (band_le s.pos)).trans (safe_sub s.pos))
  have l : 0 < R := s.pos
  have p : Rigidity.Path a (R/10^99) n g := by
    refine ⟨by positivity,by linarith only [s.small],s.base,fun _ v ↦ s.free _ (y v),
      ⟨s.pull.ana.mono y,fun _ v ↦ s.pull.ends _ (y v)⟩,?_⟩
    rintro (_|i) k t x u
    · omega
    have q := found.movement s high (by omega : n-(i+1) < n)
      (Rigidity.marks s.pull t) (m u)
    have j : 0 < dist (Rigidity.point g (i+1) x) (g x) :=
      dist_pos.mpr (marks_apart s.free s.pull k t x (y u)).symm
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm (g x)]
    apply lt_of_mul_lt_mul_left _ l.le
    linarith only [q,mul_lt_mul_of_pos_right (mem_ball.mp u) j,mul_pos l j]
  exact p.unique (mem_ball.mpr (by linarith only [d])) e

public theorem near_preimage (z : critical n b = 0) (e : b ≠ a)
    (u : 1 ≤ B) (d : 10^99*B*dist b a < R) :
    ∃ x, (quad a)^[n] x = 0 ∧ x ≠ a ∧ B*dist x a < r := by
  have k : 10^99*dist b a < R := by
    linarith only [d,mul_le_mul_of_nonneg_right u
      (dist_nonneg (x:=b) (y:=a))]
  have v : b ∈ ball a (band R) := mem_ball.mpr (by unfold band safe; linarith only [k,s.pos])
  have t := ball_subset_ball (band_le s.pos) v
  have j := safe_sub s.pos t
  obtain ⟨f,h,w⟩ := Punctures.extend s.free j le_rfl ((critical_eq _ _).symm.trans z)
  have l : f a ≠ a := by
    intro p
    apply e
    exact (found.unique s high ((s.pull.unique h s.free le_rfl
      (mem_ball_self s.pos) (s.base.trans p.symm) j).trans w) k).symm
  refine ⟨_,h.ends a (mem_ball_self s.pos),l,lt_of_not_ge fun m ↦ ?_⟩
  obtain ⟨y,⟨i,p,q⟩,o⟩ := found.attains
  obtain ⟨Y,c,rfl⟩ := moving s.free p.le q s.pos
  have a₁ := h.distinct s.pull s.free le_rfl le_rfl s.pos (by rwa [s.base])
  have a₂ (x) (b : x ∈ ball a R) : Y x ≠ f x := fun g ↦
    depth_lt s.free b p le_rfl (c.ends _ b) (by rw [g]; exact h.ends _ b)
  have a₃ := Peers.avoids c.ana s.pull.ana h.ana a₁ (fun _ y ↦ distinct s p c y) a₂
  have tiny : b ∈ ball a (safe (R)/ (B+12)) := by
    rw [mem_ball,lt_div_iff₀ (by linarith : 0 < B+12),safe]
    linarith only [d,k,s.pos]
  have b₁ := factor_linear s.pos a₃ a₁ u (by rwa [s.base,o]) tiny
  have b₂ := found.movement s high p c v
  have b₃ := dist_pos.mpr (a₁ b j)
  rw [w] at b₁ b₃
  linarith only [b₂,mul_lt_mul_of_pos_right d b₃,
    mul_le_mul_of_nonneg_left b₁ (dist_nonneg (x:=b) (y:=a)),mul_pos s.pos b₃]

end Nearest

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
