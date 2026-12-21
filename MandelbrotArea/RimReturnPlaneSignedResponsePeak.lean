module

public import MandelbrotArea.RimReturnPlaneSignedResponseComponent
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# An obstruction from signed mixed moments at the strict-prefix scale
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
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Tangent
open Coupling Concentration

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

public lemma rescale (h : 1 ≤ M) (p : 0 < K)
    (D : before c n ≤ K) (J : moment c n ≤ ‖critical k c‖^2*K^2)
    (G : ∀ i ≤ n, ‖joint c i‖ ≤ θ/M^2*‖critical k c‖^2*K^2) :
    Data c k n (M/K) (M^2) θ := by
  have v := one_pos.trans_le h
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ p]
    exact (mul_le_mul_of_nonneg_left D v.le).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [h]) p.le)
  · rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left J (sq_nonneg M)]
  · intro i I
    have Y := G i I
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at Y
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [Y]

/-- Under failure, at the strict-prefix scale, either a peak or a
center at bounded distance forces an actual large complex partial sum. -/
public theorem obstruction (b : 1 ≤ B) (t : 1 ≤ T) (h : 1 ≤ M) :
    ∃ η > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {k : ℕ} {K : ℝ}, n ≤ k → Shielded c k B →
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
        0 < K → before c n ≤ K → moment c n ≤ ‖critical k c‖^2*K^2 →
        (4*K ≤ M*‖velocity c n‖ ∨ 8*proximity c n*K < M) →
        ∃ i ≤ n, η*‖critical k c‖^2*K^2 < ‖joint c i‖ := by
  obtain ⟨θ,p,H⟩ := coverage b t (M^2)
  have v := one_pos.trans_le h
  refine ⟨θ/M^2,by positivity,?_⟩
  intro c s f
  filter_upwards [not_frequently.mp (mt (H s) f)] with n hn
  intro k K I U Y q D J X
  by_contra! Z
  apply hn
  refine ⟨k,I,M/K,U,Y,rescale h q D J Z,?_⟩
  rwa [div_mul_eq_mul_div,le_div_iff₀ q,lt_div_iff₀ q]

/-- In a bounded distance window the signed sum lower bound
requires no terminal velocity assumption. -/
public theorem distance (b : 1 ≤ B) (t : 1 ≤ T) (h : 1 ≤ M) :
    ∃ η > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {k : ℕ}, n ≤ k → Shielded c k B →
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
        proximity c n*before c n ≤ M →
        proximity c n^2*moment c n ≤ M^2*‖critical k c‖^2 →
        ∃ i ≤ n, η*‖critical k c‖^2 < proximity c n^2*‖joint c i‖ := by
  obtain ⟨η,e,H⟩ := obstruction b t (by linarith only [h] : 1 ≤ 9*M)
  have v := one_pos.trans_le h
  refine ⟨η*M^2,by positivity,?_⟩
  intro c s f
  filter_upwards [H s f] with n hn
  intro k I U Y D J
  have g := proximity_pos s.exceptional_mem.2 n
  obtain ⟨i,l,W⟩ := hn I U Y (K:=M/proximity c n) (by positivity)
    (by rwa [le_div_iff₀' g])
    (by
      rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [J])
    (Or.inr (by rw [mul_assoc,mul_div_cancel₀ _ g.ne'];linarith only [v]))
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at W
  exact ⟨i,l,by linarith only [W]⟩
end Signed
end Tangent
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
