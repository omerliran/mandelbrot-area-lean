module

public import MandelbrotArea.RimReturnPlaneSeparatorMargins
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
# Access to a fast preimage in the presence of a cumulative gain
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}


open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span

open Punctures.Contacts

/-- A gain in the time window would make a very fast earlier
landing accessible from the first mark in phase space, avoiding all
controlled terminal roots. The two derivative cutoffs are free. -/
public theorem Portion.access (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ U ρ : ℝ, 0 < ρ ∧ ∀ C D : ℝ, 0 < C → 0 < D →
      ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} (κ I ν : ι → ℕ) (v : ι),
        Portion c (κ v) (I v) (ν v) B T η →
        I v ≤ n → ν v ≤ n → n < κ v →
        (1+δ)*proximity c (κ v) ≤ proximity c n →
        let Z := mark c κ I
        ∃ x : ℂ, x ≠ 0 ∧ Rescaling.Growth.Crossing
          (corridor (segment c κ ν Z v) U C ρ) ρ 0 x ∧
          ∃ j ≤ ν v+1, (quad c)^[j] (critical (κ v) c*(Z v+x)) = 0 ∧
            D < ‖mulAt c (critical (κ v) c*(Z v+x)) j‖ := by
  obtain ⟨A,h,J⟩ := Portion.margins (c:=c) (B:=B) t e
  have A₀ := one_pos.trans_le h
  have L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b
  obtain ⟨K,d,k,p,H⟩ := road s f d₀ L h
  let ρ := d/(4*A)
  have P : 0 < ρ := by unfold ρ; positivity
  have r := s.exceptional_mem.2
  refine ⟨K*(K*T),ρ,P,?_⟩
  intro C D q y
  filter_upwards [H C q,free_unbounded r f d₀ L y] with n W G
  intro ι κ I ν v w i₀ m₀ n₀ E Z
  have V := w.time
  have R := proximity_pos r n
  have Q := Punctures.Contacts.gap_clear c n
  have E₀ : (1+δ)*proximity c (n+1+(κ v-(n+1))) ≤ proximity c n := by
    rwa [show n+1+(κ v-(n+1)) = κ v by omega]
  obtain ⟨a,l,m,o,j⟩ := center_block r d₀ E₀
  have Y : a ∈ ball c (proximity c n) := mem_ball.mpr (lt_of_not_ge fun X ↦ by
    linarith only [j,X,mul_pos d₀ (R.trans_le X)])
  let h₁ := n+l-I v
  have h₂ : h₁ ≤ ν v := by unfold h₁; omega
  have h₃ := h₂.trans m₀
  have O : (quad a)^[h₁+1] (critical (I v) a) = 0 := by
    rw [critical_split,show I v + (h₁+1) = n+(l+1) by unfold h₁; omega]
    exact o
  obtain ⟨F,g,z⟩ := Punctures.extend Q Y (Nat.succ_le_succ h₃) O
  obtain ⟨A₁,A₂,A₃⟩ := J w
  have X := G R Q j i₀ h₃ (A₁ _ n₀.le) g z
  obtain ⟨B₁,B₂⟩ := W R Q i₀ m₀ h₂ j (A₁ _ n₀.le)
    (fun h l z y ↦ (A₃ h l z y).1) g z
  have Z₀ := g.ends _ (mem_ball_self R)
  have S := (A₃ _ (Nat.succ_le_succ h₂) _ Z₀).2
  have N : F c ≠ critical (I v) c := by
    intro u
    rw [u,dist_self,mul_zero] at S
    exact (norm_pos_iff.mpr (s.no_center _)).not_ge S
  have L₁ : 4*ρ*‖critical (κ v) c‖ ≤ d*dist (F c) (critical (I v) c) := by
    unfold ρ
    field_simp
    linarith only [S]
  have K₀ : 0 < K := by linarith only [k]
  have L₂ := B₁.trans (mul_le_mul_of_nonneg_left A₂ K₀.le)
  rw [← mul_assoc] at L₂
  obtain ⟨U₁,U₂⟩ := normalized_path s κ ν Z v _ (F c) rfl K₀ P N L₂ L₁ B₂
  refine ⟨_,U₁,U₂,_,Nat.succ_le_succ h₂,?_⟩
  rw [add_sub_cancel,mul_div_cancel₀ _ (s.no_center _)]
  exact ⟨Z₀,X⟩

public theorem access (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ U ρ : ℝ, 0 < ρ ∧ ∀ C D : ℝ, 0 < C → 0 < D →
      ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} (κ I ν : ι → ℕ) (v : ι),
        Ends c (κ v) (I v) (ν v) B T η →
        I v ≤ n → ν v ≤ n → n < κ v →
        (1+δ)*proximity c (κ v) ≤ proximity c n →
        let Z := mark c κ I
        ∃ x : ℂ, x ≠ 0 ∧ Rescaling.Growth.Crossing
          (corridor (segment c κ ν Z v) U C ρ) ρ 0 x ∧
          ∃ j ≤ ν v+1, (quad c)^[j] (critical (κ v) c*(Z v+x)) = 0 ∧
            D < ‖mulAt c (critical (κ v) c*(Z v+x)) j‖ := by
  obtain ⟨d,p,H⟩ := portions s b t e
  obtain ⟨U,ρ,j,G⟩ := Portion.access s f d₀ b t p
  refine ⟨U,ρ,j,?_⟩
  intro C D r y
  filter_upwards [G C D r y] with n W
  intro ι κ I ν v w
  exact W κ I ν v (H w)

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
