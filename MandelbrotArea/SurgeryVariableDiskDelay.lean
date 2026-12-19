module

public import MandelbrotArea.SurgeryVariableDiskCrowd
public import MandelbrotArea.SurgeryWideFlatPacked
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
# Local obstruction through the first visit to four times the annulus radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix

public lemma start (p : 0 < r) (b : ∀ i, i+1 < m → 4*r ≤ ‖critical i c‖)
    (d : r^2 ≤ dist y c) (h : dist y c ≤ 9*r^2) :
    LocalCubic.Target.Start c y m (r^2) := by
  intro i l
  cases i with
  | zero =>
    rw [dist_comm]
    exact d
  | succ i =>
    have a := pow_le_pow_left₀ (by positivity) (b i (by omega)) 2
    have x := dist_triangle (critical (i+1) c) y c
    rw [square_distance] at x
    linarith only [x,a,h,sq_pos_of_pos p]

public lemma avoiding (p : 0 < r) (b : ∀ i, i+1 < m → 4*r ≤ ‖critical i c‖)
    (j : k < m) (h : dist x c ≤ 9*r^2) : Avoiding c x c k r 1 := by
  intro z R t e v d
  apply land e rfl
  intro i l
  cases i with
  | zero => exact d
  | succ i =>
    have a := pow_le_pow_left₀ (by positivity) (b i (by omega)) 2
    have y := dist_triangle (critical (i+1) c) ((quad c)^[k] z) c
    rw [square_distance] at y
    linarith only [y,t.value,h,a,v,sq_pos_of_pos p,dist_triangle ((quad c)^[k] z) x c]

public theorem delay :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c y : ℂ} {m k : ℕ} {r : ℝ},
      0 < r → (∀ i, i+1 < m → 4*r ≤ ‖critical i c‖) →
      0 < k → k < m → dist y c ≤ 9*r^2 → ¬WideFlat.DiskAt c y k (r^2) ε := by
  let α : ℝ := 1/100000000
  have a : 0 < α := by unfold α; norm_num
  have w : 32768*α ≤ 1 := by unfold α; norm_num
  obtain ⟨M,B⟩ := Span.Circuit.reach (18/α)
  obtain ⟨θ,p,_,W⟩ := WideFlat.around (by norm_num : (0:ℝ)<1) le_rfl a w M
    (by norm_num : (0:ℝ)<1)
  refine ⟨θ,p,?_⟩
  intro c y m k r e b i j h D
  have V : Span.Circuit.linked (closedBall c (9*r^2)) (α*r^2) y M c := by
    apply B (convex_closedBall _ _).isPreconnected (mem_closedBall.mpr h)
      (mem_closedBall_self (by positivity)) (by positivity)
    intro z t
    rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
    linarith only [mem_closedBall.mp t,h,dist_triangle_right z y c]
  have H : Extension.Disk c y k r α θ := by
    intro z t
    exact D z (mem_closedBall.mpr (by unfold α at t; linarith only [mem_closedBall.mp t]))
  have Y := (W e (fun _ u ↦ ⟨c,avoiding e b j (mem_closedBall.mp u)⟩) V H).center a
  rw [← critical_eq,← Nat.sub_add_cancel i,square_distance] at Y
  have A := pow_le_pow_left₀ (by positivity) (b (k-1) (by omega)) 2
  linarith only [Y,A,sq_pos_of_pos e]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
