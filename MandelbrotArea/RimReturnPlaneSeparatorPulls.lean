module

public import MandelbrotArea.RimReturnPlaneSeparatorModulus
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
# Closeness of two precritical points at the initial parameter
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

public lemma pulls_apart (C : Schottky.clear c R n) (X : Pull c R m Y)
    (U : Pull c R h Z) (I : m ≤ n) (J : h ≤ n) (r : 0 < R) (g : Z c ≠ Y c)
    (x : ℂ) (v : x ∈ ball c R) : Z x ≠ Y x := by
  intro e
  rcases lt_trichotomy h m with q|q|q
  · apply X.simple_root q v
    change (quad x)^[h] (Y x) = 0
    rw [← e,U.ends x v]
  · subst h
    exact g (U.unique X C I v e (mem_ball_self r))
  · apply U.simple_root q v
    change (quad x)^[m] (Z x) = 0
    rw [e,X.ends x v]

/-- Two precritical points which come close on a compact subdisk
must start close at the disk center. Their depths can be different. -/
public lemma pulls_close (H : ℝ) (p : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c a : ℂ} {R r D : ℝ} {m h n : ℕ} {Y Z : ℂ → ℂ},
      Schottky.clear c R n → Pull c R m Y → Pull c R h Z → m ≤ n → h ≤ n →
      0 < m → 0 < h → Punctures.Core c R r D H → 0 ≤ r → a ∈ closedBall c r →
      dist (Z a / Y a) 1 ≤ η → dist (Z c) (Y c) ≤ τ*‖Z c‖ := by
  let K := max 1 (1/τ)
  have k : 1 ≤ K := le_max_left ..
  let L := Punctures.cost H K
  have q : 1 ≤ L := Punctures.cost_one k H
  have t := one_pos.trans_le q
  refine ⟨1/(2*(L+1)),by positivity,?_⟩
  intro c a R r D m h n Y Z C X U I J M G V d W g
  have O := mem_closedBall_self (x:=c) d
  have R₀ := dist_nonneg.trans_lt (mem_ball.mp (V.inside O))
  have N (x) (v : x ∈ ball c R) : Y x ≠ 0 := X.simple_root M v
  have P (x) (v : x ∈ ball c R) : Z x ≠ 0 := U.simple_root G v
  by_cases A : Z c = Y c
  · rw [A,dist_self];positivity
  have S := Rescaling.carry V O W k U.ana (U.ana.fun_sub X.ana) P
    (fun x v ↦ sub_ne_zero.mpr (pulls_apart C X U I J R₀ A x v)) (by
      intro x v j
      exact N x v (sub_eq_self.mp j.symm))
  by_contra! B₀
  have E : ‖Z c‖ ≤ K*‖Z c-Y c‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    rw [one_div,le_inv_mul_iff₀ p,← dist_eq_norm]
    exact B₀.le
  have F : ‖Z a‖ ≤ L*‖Z a-Y a‖ := S.upper E
  have X₀ := norm_pos_iff.mpr (N a (V.inside W))
  have Q := scale_dist (Y a) (Z a) (Y a)
  rw [div_self (N a (V.inside W))] at Q
  rw [Q,div_le_iff₀ X₀,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),
    dist_eq_norm] at g
  linarith only [g,F,norm_sub_norm_le (Y a) (Z a),norm_sub_rev (Y a) (Z a),X₀]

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
