module

public import MandelbrotArea.SurgeryLastDiskData
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Moving a large logarithmic derivative between two points of the last disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}

public theorem large :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x w : ℂ} {r : ℝ} {n i : ℕ},
      c ∉ attracting → Clear c n r → i < n →
      dist x c ≤ r^2 → dist w c ≤ 33*r^2 →
      C < r^2*Rescaling.speed c i w →
        1 < ‖deriv ((quad c)^[i]) x‖^2*r^2 := by
  obtain ⟨N,h⟩ := capacity 64 (by norm_num : (0:ℝ) < 64)
  obtain ⟨C,o,F⟩ := PhaseTube.log_bound (by norm_num : (0:ℝ) < 64) 1 one_pos h
  refine ⟨C,o,?_⟩
  intro c x w r n i s P l X W q
  have p := sq_pos_of_pos P.pos
  let S := closedBall c (33*r^2)
  have x₀ : x ∈ S := mem_closedBall.mpr (by linarith only [p,X])
  have w₀ : w ∈ S := mem_closedBall.mpr W
  have V (z) (v : z ∈ S) : dist z x ≤ 64*r^2 := by
    linarith only [mem_closedBall.mp v,X,p,dist_triangle_right z x c]
  have D : Growth.Crossing S (64*r^2) x w := by
    exact fun _ a b ↦ b x x₀ w w₀ ((dist_comm _ _).trans_le (V _ w₀)) a
  by_contra! e
  apply q.not_ge
  apply F p V x₀ D (iterate_entire c i) _ _ e
  · intro z v y k
    have t : dist y c ≤ 300*r^2 := by
      linarith only [mem_closedBall.mp v,mem_ball.mp k,dist_triangle y z c,p]
    linarith only [pow_le_pow_left₀ (by have := P.pos; positivity)
      (P.lower s l t) 2,p]
  intro z v y k
  have t : dist y c ≤ 1000*r^2 := by
    linarith only [mem_closedBall.mp v,mem_ball.mp k,dist_triangle y z c,p]
  rw [(state c y i).2.deriv]
  exact unramified fun _ j ↦ P.strict (j.trans l) t

end LastDisk

end
end MandelbrotArea.Periods.Surgery
