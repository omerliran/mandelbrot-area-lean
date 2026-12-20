module

public import MandelbrotArea.RimReturnPlaneSeparatorRapid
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
# Two-sided control of distances at every shielded return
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

public lemma mass_geometric (p : 0 ≤ K) (l : 1 < L)
    (h : ∀ i : ℕ, ‖dyn c i‖ ≤ K*L^i) (n : ℕ) :
    mass c n ≤ K/(L-1)*L^n := by
  have d := sub_pos.mpr l
  apply le_trans (Finset.sum_le_sum (s:=Finset.range n) fun i _ ↦ h i)
  rw [← Finset.mul_sum,geom_sum_eq l.ne',← mul_div_assoc,div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right d).mpr (by linarith only [p])

public theorem forward_growth (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L) (A : ℝ) (p : 0 ≤ K)
    (h : ∀ i : ℕ, ‖dyn c i‖ ≤ K*L^i) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n, L^(n-k)*‖critical k c‖ ≤ A →
      proximity c k < (1+δ)*proximity c n := by
  have q := sub_pos.mpr l
  filter_upwards [large_mass s f b d l A (le_max_left 1 (K/(L-1)*A))] with k F t n N
  by_contra! Y
  have G := F t n N Y
  apply G.not_ge
  apply le_trans _ (le_max_right ..)
  apply le_trans (mul_le_mul_of_nonneg_left (mass_geometric p l h _) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left N (div_nonneg p q.le)]

/-- For every shielded return there is forward as well as backward
control on a time interval of logarithmic length. -/
public theorem two_sided (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d : 0 < δ) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n, (4:ℝ)^((k-n)+(n-k))*‖critical k c‖ ≤ A →
      proximity c k < (1+δ)*proximity c n ∧ proximity c n < (1+δ)*proximity c k := by
  have l : (1:ℝ) < 4 := by norm_num
  have g : ∀ i : ℕ, ‖dyn c i‖ ≤ 1*4^i := fun i ↦ by
    rw [one_mul]
    exact (Dirichlet.estimates s.exceptional_mem.1 i).1
  filter_upwards [forward_growth s f b d l A zero_le_one g,
    Separator.logarithmic s f b d l A] with k H G y n N
  exact ⟨H y n ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ l.le (Nat.le_add_left _ _)) (norm_nonneg _)).trans N),
    G y n ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ l.le (Nat.le_add_right _ _)) (norm_nonneg _)).trans N)⟩

public theorem forward_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L)
    (p : 0 ≤ K) (h : ∀ i : ℕ, ‖dyn c i‖ ≤ K*L^i)
    (g : ∃ᶠ k in atTop, Shielded c k B ∧ ∃ n, L^(n-k)*‖critical k c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c k) : Ample c := by
  by_contra f
  obtain ⟨_,⟨y,n,N,D⟩,H⟩ := (g.and_eventually (forward_growth s f b d l A p h)).exists
  exact (H y n N).not_ge D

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
