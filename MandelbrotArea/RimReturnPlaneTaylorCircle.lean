module

public import MandelbrotArea.RimReturnPlaneTaylorResidue
public import MandelbrotArea.RimReturnPlanePostCircle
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
# Uniform test circles around isolated orbit points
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
public theorem circle (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {c : ℂ} {k i : ℕ},
      InfiniteReturns c → Shielded c k B → σ ≤ ‖point c k i‖ → ‖point c k i‖ ≤ T →
      ∃ r : ℝ, 0 < r ∧ r < σ ∧ ∀ z ∈ sphere (point c k i) r, TestedOn c k M z := by
  obtain ⟨d,q,H⟩ := Sweep.hole b t (show 0 < σ/4 by positivity)
  let M := max 1 (max (T+σ) (max (1/d) (1/(σ/2))))
  have a : 1 ≤ M := le_max_left _ _
  have g : T+σ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have j : max (1/d) (1/(σ/2)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h : 1/M ≤ d := (one_div_le (one_pos.trans_le a) q).mpr ((le_max_left _ _).trans j)
  have h₀ : 1/M ≤ σ/2 := (one_div_le (one_pos.trans_le a) (half_pos p)).mpr
    ((le_max_right _ _).trans j)
  refine ⟨M,a,?_⟩
  intro c k i s v w t₀
  have f := norm_pos_iff.mpr (s.no_center k)
  have e : ‖critical i c‖ ≤ T*‖critical k c‖ := by
    rwa [point,norm_div,div_le_iff₀ f] at t₀
  obtain ⟨R,z,F⟩ := H s v e
  let r := R/‖critical k c‖
  have L : σ/4 ≤ r := (le_div_iff₀ f).mpr z.1
  have P : r ≤ 2*(σ/4) := (div_le_iff₀ f).mpr z.2
  refine ⟨r,by linarith only [L,p],by linarith only [P,p],?_⟩
  intro y m
  have V := mem_sphere.mp m
  have U := V
  rw [dist_eq_norm] at U
  refine ⟨?_,?_,?_⟩
  · linarith only [h₀,P,U,w,norm_sub_norm_le (point c k i) y,norm_sub_rev y (point c k i)]
  · linarith only [P,p,g,U,t₀,norm_sub_norm_le y (point c k i)]
  intro j l
  have b₀ : d < |dist (point c k j) (point c k i)-r| := by
    unfold point r
    rw [Plane.shifted (s.no_center k),mul_div_cancel₀ _ (s.no_center k),
      ← sub_div,abs_div,abs_of_pos f,lt_div_iff₀ f]
    exact F _ l
  let u := point c k j
  change 1/M ≤ dist u y
  rcases lt_abs.mp b₀ with r|r
  · linarith only [r,h,V,dist_triangle u y (point c k i)]
  linarith only [r,h,V,dist_triangle y u (point c k i),dist_comm u y]

public lemma circle_charge (Ω : Source c k r ρ A B δ) (g : Chain c k β₀)
    (w : i < j) (S : Single c k i j σ) (p : 0 < d) (e : d < σ) (m : 1 ≤ M)
    (t : ∀ z ∈ sphere (point c k i) d, TestedOn c k M z)
    (L : ∀ z, TestedOn c k M z → ‖response c k i j a β₀ z‖ ≤ X) (N : ℕ) :
    ‖charge c k j i‖ ≤ d*(X+‖a‖*(majorant N M*allowance c k A N)) := by
  obtain ⟨b,h⟩ := (double Ω le_rfl g N).bound
  apply detect Ω.returns w S p e (G:=fun z ↦ a*poly b z) (fun z q ↦
    analyticAt_const.mul (full_analytic b z q))
  intro z m₀
  have j₀ := L z (t z m₀)
  have u := norm_sub_le_norm_sub_add_norm_sub (part c k i z - part c k j z)
    (a*corrected c k (form c k β₀) (rate c k) z) (a*poly b z)
  rw [← mul_sub,norm_mul] at u
  exact u.trans (add_le_add j₀ (mul_le_mul_of_nonneg_left (h _ m z (t z m₀)) (norm_nonneg _)))

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
