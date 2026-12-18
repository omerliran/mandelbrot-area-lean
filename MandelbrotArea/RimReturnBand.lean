module

public import MandelbrotArea.RimReturnConnected
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Growth of a connected union of disks of decreasing derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

/-- The ordered times are indexed by critical values P_i. -/
@[expose] public def Band (c : ℂ) (n : ℕ) (R K : ℝ) (I : Finset ℕ) :=
  (∀ i ∈ I, i < n ∧ 4*R < ‖critical i c‖ ∧ ‖critical i c‖ ≤ 257*R ∧
    K * ‖dyn c (i+1)‖ < ‖dyn c (n+1)‖) ∧
  ∀ i ∈ I, ∀ j ∈ I, i < j → K * ‖dyn c (i+1)‖ < ‖dyn c (j+1)‖

/-- Each marked point gets a ball of radius ε R. -/
@[expose] public def hull (c : ℂ) (R ε : ℝ) (I : Finset ℕ) :=
  closedBall (0:ℂ) (4*R) ∪ ⋃ i ∈ I, closedBall (critical i c) (ε*R)

variable {I : Finset ℕ}

public lemma hull_insert (j : ℕ) :
    hull c R ε (insert j I) = hull c R ε I ∪ closedBall (critical j c) (ε*R) := by
  ext x
  simp [hull,or_left_comm,or_comm]

public lemma Band.insert (p : Band c n R K I)
    (x : j < m) (y : m ≤ n) (o : 4*R < ‖critical j c‖)
    (z : ‖critical j c‖ ≤ 257*R) (w : K * ‖dyn c (j+1)‖ < ‖dyn c (m+1)‖)
    (l : ‖dyn c (m+1)‖ ≤ ‖dyn c (n+1)‖)
    (b : ∀ i ∈ I, m ≤ i ∧ ‖dyn c (m+1)‖ ≤ ‖dyn c (i+1)‖) :
    Band c n R K (insert j I) := by
  constructor
  · intro i e
    rcases Finset.mem_insert.mp e with rfl|e
    · exact ⟨x.trans_le y,o,z,w.trans_le l⟩
    exact p.1 i e
  intro i e k f d
  rcases Finset.mem_insert.mp f with rfl|f
  · have v := (Finset.mem_insert.mp e).resolve_left d.ne
    have h := (b _ v).1
    omega
  rcases Finset.mem_insert.mp e with h|h
  · rw [h];exact w.trans_le (b _ f).2
  exact p.2 i h k f d

public lemma extended (h : IsPreconnected (hull c R ε I)) (b : 0 < R)
    (u : ε ≤ 1) (q : hull c R ε I ⊆ closedBall 0 (256*R))
    (l : ‖critical j c‖ ≤ 128*R)
    (y : critical j c ∈ tube (hull c R ε I) (ε*R)) :
    IsPreconnected (hull c R ε (insert j I)) ∧
    hull c R ε (insert j I) ⊆ closedBall 0 (256*R) := by
  rw [hull_insert]
  obtain ⟨x,k,d⟩ := y
  rw [dist_comm] at d
  refine ⟨h.union' ⟨x,k,mem_closedBall.mpr d.le⟩ (convex_closedBall _ _).isPreconnected,
    union_subset q ?_⟩
  intro z m
  have t := dist_triangle z (critical j c) 0
  rw [dist_zero_right,dist_zero_right] at t
  apply mem_closedBall_zero_iff.mpr
  linarith only [mem_closedBall.mp m,t,mul_le_of_le_one_left b.le u,b,l]

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
