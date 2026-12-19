module

public import MandelbrotArea.SurgeryFlightPressureLimit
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
# Vanishing transport deficit near the critical point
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
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}

public structure Tested (c : ℂ) (κ₀ : ι → ℕ) (l : Filter ι)
    (Z₀ : ι → ℂ → ℂ) (B : ℝ) : Prop where
  shield : ∀ i, Shielded c (κ₀ i) B
  budgets : ∃ X₀ : ι → ℝ, Tendsto X₀ l (𝓝 0) ∧ ∀ i, Budget c 0 (Z₀ i) (X₀ i)

public theorem saturate [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ K) (T : Tested c κ₀ l Z₀ B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {ν₀ P₀ V₁ Y G p v z y H},
    Passage c κ₀ ν₀ P₀ V₁ Y G p v l K →
    0 < ‖z‖ → ‖z‖ < ρ → ‖y‖ < 1 → z^2 = G y →
    Regular l (forms c κ₀ Z₀) H z → Regular l (forms c κ₀ Z₀) H (v*y) →
    Flight.deficit ((deriv G y)^2*H z) (4*G y*v^2*H (v*y)) = 0 := by
  obtain ⟨ρ,r,Q⟩ := witness b t
  obtain ⟨X₀,x,J⟩ := T.budgets
  refine ⟨ρ,r,?_⟩
  intro ν₀ P₀ V₁ Y G p v z y H h u k m e a f
  have L := loss_limit s h m e (q₀:=l ×ˢ 𝓝 z) tendsto_fst tendsto_snd a f
  refine le_antisymm ?_ (Flight.nonnegative _ _)
  by_contra! d
  obtain ⟨ε,j,w⟩ := exists_between (div_pos d (slope_pos h.family m))
  obtain ⟨U,M,V,R,F⟩ := eventually_prod_iff.mp (L.eventually (lt_mem_nhds w))
  obtain ⟨η,o,A⟩ := Metric.mem_nhds_iff.mp R
  let β := min (min η (ρ-‖z‖)) (min 1 ‖z‖)
  have d₁ : 0 < β := lt_min (lt_min o (sub_pos.mpr k)) (lt_min one_pos u)
  have d₂ : β ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have d₃ : β ≤ ‖z‖ := (min_le_right _ _).trans (min_le_right _ _)
  have d₄ : β ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have d₅ : ‖z‖+β ≤ ρ := by
    linarith only [show β ≤ ρ-‖z‖ from (min_le_left _ _).trans (min_le_right _ _)]
  obtain ⟨C,i,E⟩ := Q β d₁ d₂
  obtain ⟨j₀,v₀,y₀⟩ := (M.and ((x.const_mul 4).eventually
    (gt_mem_nhds (show 4*0 < C*ε by rw [mul_zero]; positivity)))).exists
  obtain ⟨z₀,r₀,w₀⟩ := E s (T.shield j₀) (h.marker j₀) d₃ d₅ (J _) y₀
  exact w₀.not_ge (le_of_lt (F v₀ (A (ball_subset_ball d₄ r₀))))

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
