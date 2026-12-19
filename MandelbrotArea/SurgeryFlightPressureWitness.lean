module

public import MandelbrotArea.SurgeryFlightPressureScale
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Small transfer deficit inside arbitrary normalized test disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures

public theorem witness (b : 1 ≤ B) (t : 1 ≤ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ {c p v x : ℂ} {G F : ℂ → ℂ}
        {k n : ℕ} {X ε : ℝ},
      InfiniteReturns c → Shielded c k B → Marker c k n G p v K →
      η ≤ ‖x‖ → ‖x‖+η ≤ ρ → Budget c 0 F X → 4*X < C*ε →
      ∃ z ∈ ball x η, loss c (critical k c) n F z < ε := by
  have l := one_pos.trans_le t
  obtain ⟨A,a,W⟩ := FlightWindow.source b
  have y := one_pos.trans_le a
  obtain ⟨ρ,r,_,H⟩ := FlightWindow.witness
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b)
    (show 0 < 1/K by positivity)
  refine ⟨ρ/A,by positivity,?_⟩
  intro η e g
  obtain ⟨θ,d,J⟩ := H (η/K) (by positivity) (by rw [div_le_iff₀ l,one_mul]; exact g.trans t)
  refine ⟨θ^2*π/A^2,by positivity,?_⟩
  intro c p v x G F k n X ε s Q M j m U V
  have Ω := W s Q (le_refl _)
  let w := critical k c/critical n c
  have w₀ : w ≠ 0 := div_ne_zero (s.no_center k) (s.no_center n)
  have h := norm_pos_iff.mpr w₀
  have z := norm_pos_iff.mpr (s.no_center n)
  have f : ‖w‖ ≤ A := by
    unfold w
    rw [norm_div,div_le_iff₀ z]
    exact Ω.earlier n M.time
  have R : 1 ≤ K*‖w‖ := by
    unfold w
    rw [norm_div,← mul_div_assoc,le_div_iff₀ z,one_mul]
    exact M.close
  obtain ⟨i,o⟩ := change h f R l e j m
  have V₁ : 4*X < θ^2*π*(ε/A^2) := by
    rwa [← mul_div_assoc,← div_mul_eq_mul_div]
  have Z : 1/K ≤ ‖dyn c (n+1)‖ := by
    rw [div_le_iff₀ l,mul_comm]
    exact M.strong
  obtain ⟨q,D,L⟩ := J s (ProjectionRate.older_shield Q M.time M.close) Z i o U V₁
  refine ⟨q/w,shift e h R l D,?_⟩
  have E := rescale c (critical n c) w n F (q/w)
  rw [mul_div_cancel₀ _ w₀,show w*critical n c = critical k c from
    div_mul_cancel₀ _ (s.no_center n)] at E
  rw [E]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le f 2)
    (Flight.nonnegative _ _)) ?_
  rw [mul_comm]
  exact (lt_div_iff₀ (sq_pos_of_pos y)).mp L

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
