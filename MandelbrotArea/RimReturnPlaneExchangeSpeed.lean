module

public import MandelbrotArea.RimReturnPlaneExchangeDetect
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
# Isolated collisions force relative motion against every earlier comparable strong rate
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

public theorem Rings.mono (h : Rings c k M Γ) (m : 1 ≤ M) (p : M ≤ R) :
    Rings c k R Γ := by
  have v : reference c k M ⊆ reference c k R :=
    image_mono (larger (one_pos.trans_le m) p)
  intro d i j x b
  obtain ⟨t,a,q⟩ := h d i j x b
  exact ⟨t,a,fun y o z H n N E W ↦ q y o z H n N E (fun k l u ↦ W k l (v u))⟩

variable {S₀ : ℝ → ℕ → Prop}

public theorem Via.mono (h : Via c M S₀) (m : 1 ≤ M) (p : M ≤ R) :
    Via c R S₀ := by
  have v (k) : reference c k M ⊆ reference c k R :=
    image_mono (larger (one_pos.trans_le m) p)
  refine ⟨h.relax,?_⟩
  intro δ i a
  obtain ⟨r,d,l,j,F⟩ := h.circles δ i a
  refine ⟨r,d,l,j,?_⟩
  intro n x z u
  obtain ⟨t,g,Q⟩ := F n x z u
  exact ⟨t,g,fun y o z H b₁ N E W ↦ Q y o z H b₁ N E (fun k l u ↦ W k l (v n u))⟩

public theorem collision_via (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (w : 0 < η) (m : 1 ≤ M)
    (q : Via c M S₀) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j n : ℕ}, ‖critical k c‖ < r → Shielded c k B → S₀ r k →
      i < j → j ≤ k → n ≤ j → η ≤ ‖dyn c (j+1)‖ → η ≤ ‖dyn c (n+1)‖ →
      Single c k i j σ → ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      ‖Moment.point c k n‖ ≤ T → Moment.fraction c i j ≤ θ →
      ∀ a : ℂ, velocity c i - velocity c j = a*rate c n → θ < ‖a‖ := by
  obtain ⟨M₀,m₀,H⟩ := Moment.circle b t p
  obtain ⟨A,g,F⟩ := FlightWindow.source b
  let M₁ := max M₀ M
  have y : M₀ ≤ M₁ := le_max_left _ _
  have z : M ≤ M₁ := le_max_right _ _
  have e := m.trans z
  have G := one_pos.trans_le g
  have U := one_pos.trans_le t
  have D := price_pos g t e w
  obtain ⟨r,C,o,h,V⟩ := prefix_estimate_via s v b A t w e (q.mono m z)
  let Z := σ*(C/(η/(8*A*T^3))+price A T M₁ η)
  let X := 1/(4*Z)
  have a₀ : 0 < Z := by unfold Z; positivity
  have X₀ : 0 < X := by unfold X; positivity
  let θ := min (1/2) (min (X^2) X)
  have f : θ ≤ 1/2 := min_le_left _ _
  have d : θ ≤ X^2 := (min_le_right _ _).trans (min_le_left _ _)
  have j₀ : θ ≤ X := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,θ,o,by unfold θ; positivity,?_⟩
  intro k i j n a W P L Y N S R I x x₁ x₂ J u E
  have Ω := F s W (norm_nonneg _)
  obtain ⟨β,g₀⟩ := QuadTransfer.construct (s.nonzero (n+1))
  obtain ⟨d₀,b₀,b₁,c₀⟩ := H s W I.1 x
  have Q := V a Ω P (L.le.trans Y) Y (N.trans Y) g₀ x₂ R (J.trans f) E
  have K := detect Ω g₀ L Y N x₁ x w S I b₀ b₁ t e
    (fun z₀ i₀ ↦ Moment.extend (c₀ z₀ i₀) m₀ y) Q
  have B₀ := charge_lower Ω (L.le.trans Y) S t x x₁
  have A₀ := separation h p (by positivity) D B₀ (by positivity) (by positivity) b₁ K
  by_contra! O
  have R₀ : Real.sqrt (Moment.fraction c i j) ≤ X :=
    (Real.sqrt_le_iff).mpr ⟨X₀.le,J.trans d⟩
  have Q₀ : 1 ≤ Z*(X+X) := A₀.trans
    (mul_le_mul_of_nonneg_left (add_le_add R₀ (O.trans j₀)) a₀.le)
  have T₀ : Z*(X+X) = 1/2 := by unfold X;field_simp;ring
  linarith only [Q₀,T₀]

public theorem collision (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (w : 0 < η) (m : 1 ≤ M)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j n : ℕ}, ‖critical k c‖ < r → Shielded c k B → Rings c k M Γ →
      i < j → j ≤ k → n ≤ j → η ≤ ‖dyn c (j+1)‖ → η ≤ ‖dyn c (n+1)‖ →
      Single c k i j σ → ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      ‖Moment.point c k n‖ ≤ T → Moment.fraction c i j ≤ θ →
      ∀ a : ℂ, velocity c i - velocity c j = a*rate c n → θ < ‖a‖ := by
  exact collision_via s v b t p w m (via_rings q)

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
