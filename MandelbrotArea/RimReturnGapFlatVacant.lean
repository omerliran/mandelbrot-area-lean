module

public import MandelbrotArea.RimReturnGapFlatMotion
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# The two possible radii of the dynamical disk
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def floorCost (A B : ℝ) :=
  Punctures.cost (2*B) (4*A) * thickness B

@[expose] public def width (A B : ℝ) := 1/(8*Punctures.cost (2*B) (4*A))

public lemma floorCost_pos (p : 1 ≤ A) (q : 1 ≤ B) : 0 < floorCost A B :=
  mul_pos (one_pos.trans_le (cost_one (by linarith only [p]) _)) (thickness_pos q)

public lemma width_pos (p : 1 ≤ A) : 0 < width A B :=
  div_pos one_pos (mul_pos (by norm_num) (one_pos.trans_le (cost_one (by linarith only [p]) _)))

public lemma width_le (p : 1 ≤ A) : width A B ≤ 1 :=
  div_le_self zero_le_one (by
    linarith only [cost_one (by linarith only [p] : 1 ≤ 4*A) (2*B)])

public theorem Scene.vacant (s : Scene c n k L η A R Y) (u : c ∉ attracting)
    (p : 0 < D) (v : r+D ≤ R) (t : 1 ≤ B) (e : r ≤ B*D)
    (h : d = width A B ∨ d = 1 ∧ ¬Close c k R r Y) :
    Vacant c k r (floorCost A B) d Y := by
  have H : Core c R r D (2*B) := ⟨p,by linarith only [v],by linarith only [e]⟩
  have V : ball c r ⊆ ball c R := fun _ y ↦ H.inside (ball_subset_closedBall y)
  refine ⟨?_,floorCost_pos s.pos t,s.pull.ana.mono V,
    fun _ m ↦ SignCross.diagonal_free s.apart (V m),?_,?_⟩
  · rcases h with rfl|⟨rfl,_⟩
    · exact width_pos s.pos
    exact one_pos
  · intro a o j l z F
    obtain ⟨Z,g,rfl⟩ := Punctures.extend s.free (V o) l.le F
    rcases h with rfl|⟨rfl,W⟩
    · have K := SignCross.compare s.guided s.mark s.pos s.apart s.free s.pull H
        (ball_subset_closedBall o) l.le g (g.ne s.free l)
      have C := one_pos.trans_le
        (cost_one (by linarith only [s.pos] : 1 ≤ 4*A) (2*B))
      unfold width
      field_simp
      exact K
    rw [mul_one]
    exact le_of_not_gt fun m ↦ W ⟨a,ball_subset_closedBall o,j,l,Z,g,m.le⟩
  intro a o j l
  cases k with
  | zero => omega
  | succ k =>
    exact SignCross.floor s.guided s.mark s.pos s.apart s.free s.pull u p v t e o
      (Nat.le_of_lt_succ l)

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
