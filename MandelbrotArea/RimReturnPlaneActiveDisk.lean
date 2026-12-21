module

public import MandelbrotArea.RimReturnPlaneActiveScale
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
# A disk criterion without velocity sums or second derivatives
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

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

namespace Switch
variable {X₆ G₆ Z₆ : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
variable {c₀ c₁ t₁ : ℝ}

namespace Active
open Response.Suffix
variable {Ψ : ℕ → ℕ → ℂ → ℂ} {J₇ J₈ L₇ : ℝ}

public theorem disk (b : 1 ≤ B) (M : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → Test c k n L M θ →
        Signed.Disk c n L (θ*‖critical k c‖^2) C := by
  obtain ⟨A,o,H⟩ := FlightWindow.source b
  let K := max 65536 (max (M*A) A)
  obtain ⟨ρ,v,v₀,J⟩ := approximate (show 65536 ≤ K from le_max_left ..)
    (show (0:ℝ) < 1/32 by norm_num)
  have e : M*A ≤ K := (le_max_left ..).trans (le_max_right ..)
  have u : A ≤ K := (le_max_right ..).trans (le_max_right ..)
  have k₀ := (one_pos.trans_le o).trans_le u
  let θ := ρ/4096/K
  have q : 0 < θ := by unfold θ;positivity
  have y : θ*K ≤ ρ/4096 := (div_mul_cancel₀ _ k₀.ne').le
  have z₀ : θ*A ≤ ρ := by
    linarith only [mul_le_mul_of_nonneg_left u q.le,y,v]
  refine ⟨θ,2*(1/θ),q,by positivity,?_⟩
  intro c k n L s U I h
  have Ω := H s U (norm_nonneg _)
  have z := Ω.clear.pos
  obtain ⟨a₀,B₀⟩ := adjust Ω h e v q y
  have f : 0 < θ*‖critical k c‖^2 := mul_pos q (sq_pos_of_pos Ω.pos)
  have P : θ*‖critical k c‖^2 ≤ ρ*(‖critical k c‖^2/A) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right z₀ z.le)
    rw [mul_assoc,Ω.scale]
  have F {a w : ℂ} (p : dist a c ≤ L) (g : dist w a ≤ θ*‖critical k c‖^2)
      (i : ℕ) (j : i ≤ n) := J Ω I a₀ (by linarith only [v,y]) B₀ p (g.trans P) i j
  have W {a w : ℂ} (p : dist a c ≤ L) (g : dist w a ≤ θ*‖critical k c‖^2)
      (i : ℕ) (j : i ≤ n) :
      ‖(quad a)^[i] w-critical i c-tangent c a i‖ ≤ ‖critical i c‖/8 := by
    linarith only [F p g i j,Ω.clear.slope (j.trans I)]
  refine ⟨h.radius,f,?_,fun _ _ p g ↦ W p g n le_rfl,?_⟩
  · intro a p i j
    exact early_nonzero s p (short_velocity s z h.radius k₀ a₀ B₀ v v₀
      (by linarith only [y,v₀]) j (Ω.clear.slope (j.le.trans I)))
      (W (w:=a) p (by rw [dist_self];exact f.le) i j.le)
  intro a p
  apply Signed.phase f c
  intro w g
  apply (F p g n le_rfl).trans
  rw [← mul_assoc (1/θ) θ,one_div θ,inv_mul_cancel₀ q.ne',one_mul]
  have e := mul_le_mul_of_nonneg_right o z.le
  rw [Ω.scale] at e
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [z,e]
end Active
end Switch
end Riccati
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
