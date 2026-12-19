module

public import MandelbrotArea.SurgeryFlightPressureEntry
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
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Uniformly preceding all visits to a prescribed disk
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

public theorem cofinal (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ {k : ℕ}, ‖critical k c‖ < r → Shielded c k B →
      ∃ n G p v, Marker c k n G p v K ∧
        ∀ i, ‖critical i c‖ ≤ T*‖critical k c‖ → n < i := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  have t₀ := one_pos.trans_le t
  have a₀ := one_pos.trans_le a
  have V : 1 ≤ 8*T^2*A :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ t)) a
  obtain ⟨L,l,U⟩ := ExteriorLift.shallow s.exceptional_mem.2 h V
  obtain ⟨N,W⟩ := eventually_atTop.1 U
  obtain ⟨u,_,m⟩ := (Finset.range (N+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  obtain ⟨K,g,J⟩ := entry b (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ L by linarith only [l]) t)
  refine ⟨K,‖critical u c‖/T,g,div_pos (norm_pos_iff.mpr (s.no_center _)) t₀,?_⟩
  intro k q Y
  obtain ⟨n,G,p,v,Z,H⟩ := J s Y
  have Ω := F s Y (le_refl _)
  refine ⟨n,G,p,v,Z,?_⟩
  intro i P
  by_cases r : i ≤ k
  · have d : N ≤ i := le_of_not_gt fun y ↦
      ((P.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ t₀).mp q)).not_ge
        (m i (Finset.mem_range.mpr (by omega))))
    have e := FlightInterior.scaled_slope Ω r P
    have A₀ : ‖dyn c (i+1)‖ ≤ 8*T^2*A := by
      apply le_of_mul_le_mul_left _ Ω.clear.pos
      linarith only [e,congrArg (fun x ↦ 8*T^2*x) Ω.scale]
    obtain ⟨j,y,z⟩ := W i d A₀
    exact (H j (by
      rw [mul_assoc]
      exact z.le.trans (mul_le_mul_of_nonneg_left P (by linarith only [l])))).trans_lt y
  exact Z.time.trans_lt (lt_of_not_ge r)

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
