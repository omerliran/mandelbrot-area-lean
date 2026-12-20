module

public import MandelbrotArea.RimReturnPlaneSeparatorMoveMatch
public import MandelbrotArea.RimReturnPlaneSeparatorWeightedQuiet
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
# Common neutral periods around selected weak visits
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

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- A single period and a single periodic point work simultaneously at all
later visits close to any of the selected weak visits. -/
public theorem weighted_near_base (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, ∃ J : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      (∀ k, Shielded c k B → Base c k (α*‖critical k c‖)) ∧
      (∀ k, Shielded c k B → (periods c k (α*‖critical k c‖) κ).card < J) ∧
      ∀ {A : ℕ}, 0 < A → ∀ {β ε : ℝ}, 0 < β → β < 1 → 0 < ε → ∀ N : ℕ,
      ∃ M : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, Shielded c k B →
        ∀ (I : Finset ℕ) (g : ℕ → ℝ), (∀ i ∈ I, i ≤ k ∧
            ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖ ≤ θ) →
          (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
          ∃ y : ℕ × ℂ, y.1 ∈ periods c k (α*‖critical k c‖) κ ∧
            ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
              (∑ i ∈ I, g i) ≤ (M:ℝ)*(∑ i ∈ V, g i) ∧
              ∀ i ∈ V, ∀ j, i ≤ j → j ≤ k → ‖critical j c‖ ≤ T*‖critical k c‖ →
                dist (critical i c) (critical j c) ≤ θ*‖critical k c‖ → Available c A k j →
                Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j y ∧
                  Repeated c k j y.1 N β ε θ := by
  obtain ⟨α,κ,o,d,κ₀,κ₂,H,E⟩ := marked_weighted b t
  obtain ⟨J,P⟩ := Extension.Base.label_ceiling κ₀ κ₂
  refine ⟨α,κ,J,o,d,κ₀,κ₂,fun _ v ↦ H s.exceptional_mem.2 v,
    fun _ v ↦ P (H s.exceptional_mem.2 v) s
    (fun _ z ↦ mem_periods.mp z),?_⟩
  intro A a β ε p q u N
  choose n e y F using fun m ↦ fixed_repeated s b t o d a p q u N m κ
  let r := fun m ↦ min ε (e m)
  have D (m : ℕ) : 0 < r m := lt_min u (y m)
  obtain ⟨M,W⟩ := E (fun m ↦ r m/2) (fun m ↦ half_pos (D m))
  obtain ⟨h,_,L⟩ := Finset.exists_max_image (Finset.range (M+1)) n ⟨0,by simp⟩
  obtain ⟨j,_,U⟩ := Finset.exists_min_image (Finset.range (M+1)) e ⟨0,by simp⟩
  obtain ⟨θ,h₀,G⟩ := W (max N (n h))
  let ρ := min θ (min (e j) (r j/2*α^2/(2*T)))
  have t₀ := one_pos.trans_le t
  have r₁ := D j
  have v₀ : 0 < ρ := by unfold ρ; exact lt_min h₀ (lt_min (y _) (by positivity))
  refine ⟨M,ρ,v₀,?_⟩
  filter_upwards [eventually_ge_atTop (n h)] with k z K I g R B₁ Z
  obtain ⟨m,v,c₀,x,V,Y,S,X,C,A₁⟩ := G (I:=I) s K (fun i w ↦
    ⟨(R i w).1,(R i w).2.1,(R i w).2.2.trans (min_le_left ..)⟩) B₁ Z
  have V₀ := Finset.mem_range.mpr (Nat.lt_succ_of_le v)
  obtain ⟨i,I₁⟩ := S
  refine ⟨x,mem_periods.mpr (A₁ i I₁).1,V,Y,⟨i,I₁⟩,?_,?_⟩
  · exact X.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast v)
      (Finset.sum_nonneg (fun t w ↦ B₁ t (Y w))))
  intro i w l l₀ l₁ z₀ y₀ P₀
  obtain ⟨I₀,U₀,X₀⟩ := R i (Y w)
  have B₂ : r j ≤ r m := min_le_min le_rfl (U m V₀)
  have Y₀ : ρ ≤ e m := (min_le_right ..).trans ((min_le_left ..).trans (U m V₀))
  have V₁ := square_close t o r₁ U₀ z₀ (norm_nonneg _)
    (y₀.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..))
      (norm_nonneg _)))
  have A₂ := move_match (le_refl (r m/2)) (A₁ i w) l₀
    (V₁.trans (mul_le_mul_of_nonneg_right (by linarith only [B₂]) (sq_nonneg _))) (D m)
  refine ⟨loosen A₂ (le_max_left ..) (min_le_left ..),?_⟩
  exact (F m k ((L _ V₀).trans z) l x c₀
    ⟨K,H s.exceptional_mem.2 K,l₁,z₀,C,P₀⟩
    ((show NearWeak c k l ρ from ⟨i,I₀,X₀,y₀⟩).mono Y₀)
    (loosen A₂ ((L _ V₀).trans (le_max_right ..)) (min_le_right ..))).reduce Y₀

public theorem weighted_near (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, ∃ J : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      (∀ k, Shielded c k B → (periods c k (α*‖critical k c‖) κ).card < J) ∧
      ∀ {A : ℕ}, 0 < A → ∀ {β ε : ℝ}, 0 < β → β < 1 → 0 < ε → ∀ N : ℕ,
      ∃ M : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, Shielded c k B →
        ∀ (I : Finset ℕ) (g : ℕ → ℝ), (∀ i ∈ I, i ≤ k ∧
            ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖ ≤ θ) →
          (∀ i ∈ I, 0 ≤ g i) → 0 < ∑ i ∈ I, g i →
          ∃ y : ℕ × ℂ, y.1 ∈ periods c k (α*‖critical k c‖) κ ∧
            ∃ V : Finset ℕ, V ⊆ I ∧ V.Nonempty ∧
              (∑ i ∈ I, g i) ≤ (M:ℝ)*(∑ i ∈ V, g i) ∧
              ∀ i ∈ V, ∀ j, i ≤ j → j ≤ k → ‖critical j c‖ ≤ T*‖critical k c‖ →
                dist (critical i c) (critical j c) ≤ θ*‖critical k c‖ → Available c A k j →
                Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j y ∧
                  Quiet c k j y.1 N β ε := by
  obtain ⟨α,κ,J,o,d,e,v,_,H,Y⟩ := weighted_near_base s b t
  refine ⟨α,κ,J,o,d,e,v,H,?_⟩
  intro A z β ε p q u N
  obtain ⟨M,θ,r,F⟩ := Y z p q u N
  refine ⟨M,θ,r,?_⟩
  filter_upwards [F] with k L K I g U X G
  obtain ⟨y,W,V,R,S,C,D⟩ := L K I g U X G
  refine ⟨y,W,V,R,S,C,?_⟩
  intro i Z j l m t₀ H₁ P₁
  have h := D i Z j l m t₀ H₁ P₁
  exact ⟨h.1,h.2.toQuiet⟩

end WeakReturn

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
