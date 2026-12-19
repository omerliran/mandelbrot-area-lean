module

public import MandelbrotArea.RimReturnPlaneDuoHorizon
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Longer observation intervals at every interior trial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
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
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

variable {u₀ : ℕ}

/-- No hypothesis on the parameter velocities is used to select the lag. -/
public theorem select (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u₀ : ℕ) :
    ∃ d θ : ℝ, 0 < d ∧ 0 < θ ∧ ∀ {c : ℂ} {k : ℕ} {ε R : ℝ},
      InfiniteReturns c → InteriorTrial c B T R η u₀ ε k → ε ≤ d →
      ∃ i j, Revisit c k i j (T+1) θ ε ∧ k+1 ≤ (u₀+1)*(k+1-i) := by
  obtain ⟨r,g,N,w,p,F⟩ := local_count b t e u₀
  refine ⟨min r 1,min g η,lt_min w one_pos,lt_min p e,?_⟩
  rintro c k ε R s ⟨_,S,i,j,h,l,u,a,H,v,O,m,n,_⟩ y
  have Y := le_min_iff.mp y
  have D := FlightInterior.Interior.of_mul v
  have time (n : ℕ) (o : n ≤ h) : k+1 ≤ (u₀+1)*(k+1-n) := by
    rw [Nat.mul_sub,show (u₀+1)*(k+1) = u₀*(k+1)+(k+1) by ring]
    have W := Nat.mul_le_mul_left (u₀+1) (show n ≤ h+1 by omega)
    omega
  have X : ‖Moment.point c k j‖ ≤ T+1 :=
    post_size (mem_visits.mpr ⟨u,n⟩) H Y.2
  rcases a.eq_or_lt with rfl|A
  · have W := (F s S u D O H).2 i (mem_visits.mpr ⟨l.le,m.trans Y.1⟩)
    exact ⟨i,h,⟨l,u,(min_le_left _ _).trans W.le,
      post_size (mem_visits.mpr ⟨l.le,m⟩) H Y.2,X,(dist_comm _ _).le.trans m⟩,time i l.le⟩
  exact ⟨h,j,⟨A,u,(min_le_right _ _).trans O,H.trans (by linarith),X,n⟩,time h le_rfl⟩

public theorem trial_horizon (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u₀ : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∀ {c : ℂ} {k m n : ℕ} {ε R : ℝ},
      InfiniteReturns c → InteriorTrial c B T R η u₀ ε k →
      0 < ε → L^(m+1)*ε ≤ 1 → n ≤ k+m*(k+1) →
      ∃ w ≤ k, dist (Moment.point c k n) (Moment.point c k w) ≤
        L^(m+1)*ε*‖Moment.point c k n‖ := by
  obtain ⟨d,θ,p,v,H⟩ := select b t e u₀
  obtain ⟨W,u,F⟩ := horizon b (show 1 ≤ T+1 by linarith) v
  let L := max (1/d) (W^(u₀+1))
  have E : 1 < L := lt_of_lt_of_le (one_lt_pow₀ u (Nat.succ_ne_zero _)) (le_max_right _ _)
  refine ⟨L,E,?_⟩
  intro c k m n ε R s V f r l
  have a : ε ≤ d := by
    have z : 1/d ≤ L^(m+1) := (le_max_left (1/d) (W^(u₀+1))).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ E.le (show 1 ≤ m+1 by omega))
    have P := (mul_le_mul_of_nonneg_right z f.le).trans r
    rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ p,one_mul] at P
  obtain ⟨i,j,O,y⟩ := H s V a
  have A : W^(m*(u₀+1)+1)*ε ≤ L^(m+1)*ε := by
    apply mul_le_mul_of_nonneg_right _ f.le
    refine le_trans ?_ (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans u.le) (u₀+1))
      (show W^(u₀+1) ≤ L from le_max_right _ _) (m+1))
    rw [← pow_mul,mul_comm (u₀+1),Nat.succ_mul]
    exact pow_le_pow_right₀ u.le (by omega)
  have B : n ≤ k+m*(u₀+1)*(k+1-i) := by
    rw [Nat.mul_assoc]
    exact l.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ y) _)
  obtain ⟨w,l,z⟩ := F s V.2.1 O f (A.trans r) B
  exact ⟨w,l,z.trans (mul_le_mul_of_nonneg_right A (norm_nonneg _))⟩

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
