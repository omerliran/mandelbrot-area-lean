module

public import MandelbrotArea.RimReturnPlaneContinuationSimultaneous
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
# Matched differences hit every sufficiently dense sample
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
open Reach
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Survivor

/-- Even unrelated sampling times cannot have positive relative density
while avoiding all matched differences. Count the translates of the sample
against the probability distribution on critical visits. -/
public theorem density {J : Finset ℕ}
    (h : heavy c y z n R ε) (l : J ⊆ Finset.range m)
    (g : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬matched c y z n R (i-j+(j-i))) :
    (J.card:ℝ) ≤ ((n:ℝ)+m)*ε := by
  obtain ⟨I,H,W,_,a,b⟩ := h
  let S := fun i ↦ J.image (i+·)
  let U := Finset.range (n+m)
  have f (i : ℕ) (p : i ∈ I) : S i ⊆ U := by
    intro t q
    obtain ⟨w,e,rfl⟩ := Finset.mem_image.mp q
    exact Finset.mem_range.mpr (Nat.add_lt_add
      (Finset.mem_range.mp (Finset.mem_filter.mp (H p)).1) (Finset.mem_range.mp (l e)))
  have E (t : ℕ) : (∑ i ∈ I, if t ∈ S i then W i else 0) ≤ ε := by
    rw [← Finset.sum_filter]
    apply le_of_lt
    apply b _ (Finset.filter_subset _ _)
    intro i w j v e
    obtain ⟨r,u,F⟩ := Finset.mem_image.mp (Finset.mem_filter.mp w).2
    obtain ⟨s,k,D⟩ := Finset.mem_image.mp (Finset.mem_filter.mp v).2
    rw [show i-j+(j-i)=r-s+(s-r) by omega]
    exact g _ u _ k (by omega)
  have T := Finset.sum_le_sum (s:=U) (fun t _ ↦ E t)
  rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul,show U.card = n+m from Finset.card_range _,
    Nat.cast_add] at T
  apply le_trans _ T
  apply le_of_eq
  calc
    (J.card:ℝ) = (J.card:ℝ) * ∑ i ∈ I, W i := by rw [a,mul_one]
    _ = ∑ i ∈ I, ∑ t ∈ U, if t ∈ S i then W i else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i p
      rw [Finset.sum_ite_mem U (S i) (fun _ ↦ W i),Finset.inter_eq_right.mpr (f i p),
        Finset.sum_const,nsmul_eq_mul,show (S i).card = J.card from
          Finset.card_image_of_injective J (fun _ _ b ↦ Nat.add_left_cancel b)]

public theorem sample {J : Finset ℕ} (h : heavy c y z n R ε)
    (l : J ⊆ Finset.range m) (p : ((n:ℝ)+m)*ε < (J.card:ℝ)) :
    ∃ i ∈ J, ∃ j ∈ J, i < j ∧ matched c y z n R (j-i) := by
  by_contra f
  apply p.not_ge
  apply density h l
  intro i a j b e q
  rcases e.lt_or_gt with r|r
  · exact f ⟨i,a,j,b,r,by simpa only [Nat.sub_eq_zero_of_le r.le,zero_add] using q⟩
  exact f ⟨j,b,i,a,r,by simpa only [Nat.sub_eq_zero_of_le r.le,add_zero] using q⟩

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
