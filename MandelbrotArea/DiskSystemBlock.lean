module

public import MandelbrotArea.DiskSystemCompare
public import MandelbrotArea.DiskSystemOriginal
public import MandelbrotArea.DiskSystemPiece
public import MandelbrotArea.DiskSystemNest
public import MandelbrotArea.DiskSystemMarks
public import MandelbrotArea.DiskSystemLegs
public import MandelbrotArea.DiskSystemEscape
public import MandelbrotArea.DiskSystemRestriction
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
# A single finite block of physical disks for the whole cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- A common block of almost coincident disks in all physical residues.
The initial number of turns also puts every critical value through
eight turns strictly inside the corresponding smallest disk. -/
public structure Block (r : ℝ) (b : Sizes) (m n : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ)
    (s : ℝ) (G : ℕ → ℂ → ℂ) (k : ℕ) : Prop where
  frame : Weak b m n x ψ φ
  slice : Slice b s
  legs : Legs m x ψ φ G
  pos : 1 ≤ k
  depth : k+20 ≤ n
  near : ∀ i ≤ m, ∀ j, k ≤ j → j ≤ k+8 →
    Nearer r (piece m x ψ φ s G i k) (piece m x ψ φ s G i j)

public lemma Block.critical (a : Block r b m n x ψ φ s G k) (q : j ≤ 8*(m+1)) :
    (quad x)^[j] 0 ∈ interior (piece m x ψ φ s G (j%(m+1)) (k+8)) := by
  have p := Nat.mod_lt j (Nat.succ_pos m)
  have d : j / (m+1) < 9 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by omega)
  have v := a.legs.orbit a.frame a.slice (Nat.le_of_lt_succ p)
    (l := j/(m+1)) (j := k+8) (by have := a.depth; omega)
  rwa [Nat.div_add_mod' j (m+1)] at v

public lemma Block.diameter (a : Block r b m n x ψ φ s G k) (u : r ≤ 1/2) :
    Metric.diam (piece m x ψ φ s G 0 k) ≤
      2 * Metric.diam (piece m x ψ φ s G 0 (k+1)) :=
  (a.near 0 (Nat.zero_le _) _ (Nat.le_succ k) (by omega)).diam u
    (a.legs.piece_compact a.frame a.slice (Nat.zero_le _) _).isBounded

public lemma Block.central (a : Block r b m n x ψ φ s G k)
    (p : ∀ t ≤ j+(k+1), (mark m t).eval x ∈ ψ '' disk) :
    (quad x)^[m+1]^[j] 0 ∈ piece m x ψ φ s G 0 (k+1) := by
  rw [a.legs.start a.frame a.slice]
  exact ⟨_,interior_subset (a.frame.layer_mem a.slice p),
    by rw [physical,eval_mark,mul_div_cancel_left₀ _ a.frame.base.ne]⟩

public lemma Block.bound (a : Block r b m n x ψ φ s G k)
    (p : physical m x '' (ψ '' disk) ⊆ ball (0:ℂ) 5) :
    piece m x ψ φ s G 0 (k+1) ⊆ ball (0:ℂ) 5 := by
  rw [a.legs.start a.frame a.slice,layer]
  exact (image_mono inter_subset_left).trans p

/-- Only the initial weak bounds and the requested accuracy enter the
number of additional returns, including at frontier parameters. -/
public theorem select_block (b : Sizes) (r : ℝ) (u : 0 < r) :
    ∃ J : ℕ, ∀ {m n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ},
      Weak b m n x ψ φ → J+20 ≤ n →
      ∃ s G k, Block r b m n x ψ φ s G k ∧ k+1 ≤ J := by
  obtain ⟨J,g⟩ := common_block b r u
  obtain ⟨s,y,z⟩ := exists_between b.upper
  have t : Slice b s := ⟨y,z⟩
  refine ⟨J+1,?_⟩
  intro m n x ψ φ h p
  obtain ⟨k,v,q,c⟩ := g h t (by omega)
  obtain ⟨G,a⟩ := h.base.legs
  exact ⟨s,G,k,⟨h,t,a,v,by omega,c G a⟩,by omega⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
