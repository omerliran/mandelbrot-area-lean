module

public import MandelbrotArea.RimReturnPlaneEchoLink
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
# A single deep cut at each shielded horizon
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

namespace Echo
open Gap.ContactsAtScale
variable {r₂ s₂ : ℝ}

public theorem cut (b : 1 ≤ B) (t : 1 ≤ C) (p : 1 ≤ L) :
    ∃ T η ε : ℝ, 1 ≤ T ∧ 0 < η ∧ 0 < ε ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
      ((∃ j < n, ‖critical j c‖ ≤ C*‖critical n c‖) ∨
        ¬Wide c n 0 (L*‖critical n c‖^2)) →
        ∃ m i, Link c n m i T η ε C L := by
  obtain ⟨A,o,H⟩ := big_radius b p
  obtain ⟨K,q,Z⟩ := located b t
  let P := A+K
  have e : 1 ≤ P := by unfold P;linarith only [o,q]
  have v := one_pos.trans_le e
  obtain ⟨d,x,Y⟩ := Sweep.hole b (le_refl (1:ℝ)) v
  let δ := d/(2*P)
  have j : 0 < δ := by unfold δ;positivity
  obtain ⟨T,η,h,D,F⟩ := depth b (show 1 ≤ 2*P by linarith only [e]) j
  refine ⟨T,η,η*(δ^4/16),h,D,by positivity,?_⟩
  intro c n s U W
  have r := norm_pos_iff.mpr (s.no_center n)
  obtain ⟨R,⟨a,y⟩,z⟩ := Y (x:=critical n c) s U (by rw [one_mul])
  have b₀ : ‖critical n c‖ ≤ R := (le_mul_of_one_le_left r.le e).trans a
  have w : 4*(L*‖critical n c‖^2)*‖dyn c n‖ ≤ R :=
    (H s U).trans ((mul_le_mul_of_nonneg_right (by unfold P;linarith only [q] : A ≤ P) r.le).trans a)
  have u : K*‖critical n c‖ < R :=
    (mul_lt_mul_of_pos_right (by unfold P;linarith only [o] : K < P) r).trans_le a
  have G {l : ℕ} (x₁ : l < n) (x₂ : ‖critical l c‖ ≤ C*‖critical n c‖) :=
    Z s.exceptional_mem.2 U x₁ x₂ u
  obtain ⟨m,g,y₀,X⟩ : ∃ m g y₀, Hit c n m R g y₀ := by
    rcases W with ⟨l,g,h⟩|e
    · obtain ⟨m,_,u⟩ := G g h
      exact ⟨m,u⟩
    by_contra! J
    apply e
    intro i j I L₀ N
    have l := L₀.trans N
    have A₀ : Backward.Inverse c (critical n c) (critical i c) (n-i) R := by
      by_contra h₀
      have E : ¬Backward.Inverse c (critical n c) (critical (n-(n-i)) c) (n-i) R := by
        rwa [Nat.sub_sub_self l]
      obtain ⟨o,_,g,v,D⟩ := Gap.ContactsAtScale.first (r.trans_le b₀) (Nat.sub_le n i) E
      exact J o g v D
    have B₀ := Suffix.injective (r.trans_le b₀) l A₀ w s
    rw [show n-i=n-j+(j-i) by omega,iterate_add] at B₀
    exact B₀.of_comp
  have Z₀ := z m X.prior.le
  rw [abs_of_neg (sub_neg.mpr X.interior),X.radius] at Z₀
  have J : δ ≤ 1-‖y₀‖ := by
    apply le_of_mul_le_mul_right _ X.chart.pos
    have Q := mul_le_mul_of_nonneg_left y j.le
    rw [← mul_assoc δ,show δ*(2*P)=d from div_mul_cancel₀ _ (by positivity)] at Q
    linarith only [Z₀,Q]
  have l := X.prior
  have I : n-m-1+1 = n-m := by omega
  have S := F s U b₀ y X J I
  have M := final_part s X w
  rw [← I] at M
  exact ⟨m,n-m-1,S,M,first_hit X G,fun _ u ↦ (bounds s X I j J S D u).1,
    fun _ u ↦ (bounds s X I j J S D u).2⟩
end Echo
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
