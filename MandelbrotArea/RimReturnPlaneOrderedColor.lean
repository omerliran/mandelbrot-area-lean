module

public import MandelbrotArea.RimReturnPlaneOrderedIndependent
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
# Past lags suffice for a uniform estimate on inverse cuts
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
/-- An admissible gap is tested at a single time, measured backwards
from the endpoint. -/
@[expose] public def past (c y z : ℂ) (n : ℕ) (R : ℝ) (i : ℕ) :=
  (quad c)^[n-i] z ∈ ball y (1024*R)

public theorem color (b : 1 ≤ B) (a : 0 < α) (N : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c y z : ℂ} {k n : ℕ} {R D : ℝ},
      InfiniteReturns c → Shielded c k B → 0 < R → 1024*R ≤ ‖y‖ →
      (∀ j < n, α*‖critical k c‖ ≤ ‖(quad c)^[j] z‖) →
      (∀ i : ℕ, critical i c ∈ ball y (1024*R) → After c k A i) →
      total c y z n R n D →
      sparse (past c y z n R) (times c y n R) N → D ≤ 1/100 := by
  let ε : ℝ := 1/(100*((N:ℝ)+1))
  obtain ⟨A,r,L⟩ := independent b a (by unfold ε;positivity : 0 < ε)
  refine ⟨A,r,?_⟩
  rintro c y z k n R D s h v p l m ⟨I,G,V,g,rfl⟩ u
  obtain ⟨F,H⟩ := u.paint
  have t (w : Fin (N+1)) :
      ∑ i ∈ I with F i = w, Univalent.Punctured.loss (V i) ≤ ε := by
    apply L (G:=G) s h v p l m (fun _ x ↦ (g _ (Finset.mem_filter.mp x).1).2)
    intro i e j d q
    obtain ⟨m₁,m₂⟩ := Finset.mem_filter.mp e
    obtain ⟨l₁,l₂⟩ := Finset.mem_filter.mp d
    have Y := H i (g i m₁).2.mem j (g j l₁).2.mem q.ne (m₂.trans l₂.symm)
    rwa [Nat.sub_eq_zero_of_le q.le,zero_add,past] at Y
  rw [← Finset.sum_fiberwise I F (fun i ↦ Univalent.Punctured.loss (V i))]
  apply (Finset.sum_le_sum (fun i _ ↦ t i)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  unfold ε
  field_simp
  norm_num

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
