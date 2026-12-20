module

public import MandelbrotArea.RimReturnPlaneSeparatorMass
public import MandelbrotArea.RimReturnPlaneOrderedPair
public import MandelbrotArea.RescaleGrowingSpan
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
# Derivative growth forced by a fast forward drop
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

public theorem early_root (s : InfiniteReturns c) (b : 1 ≤ B) (d : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k n : ℕ}, Shielded c k B → n ≤ 2*k+1 →
      (1+δ)*proximity c n ≤ proximity c k →
      ∃ i < n-k, ∃ z, (quad c)^[i] z = 0 ∧ dist z c ≤ C*‖critical k c‖^2 := by
  obtain ⟨C,v,H⟩ := Span.drop d b
  refine ⟨C*(2*10^121),one_le_mul_of_one_le_of_one_le v (by norm_num),?_⟩
  intro k n h l u
  have x : k < n := by
    by_contra! g
    linarith only [u,proximity_mono c g,mul_pos d (proximity_pos s.exceptional_mem.2 n)]
  let m := n-(k+1)
  have q : k+1+m = n := by unfold m;omega
  obtain ⟨y,j,Y,X,O⟩ := Ordered.early_hole s k
  obtain ⟨z,⟨i,I,Z⟩,V⟩ := H s.exceptional_mem.2 h (show m ≤ k by omega) (by rwa [q])
  refine ⟨i,by omega,z,Z,?_⟩
  rw [mul_assoc]
  exact (V y ⟨j,Y,X⟩).trans (mul_le_mul_of_nonneg_left O (zero_le_one.trans v))

/-- A definite drop on a logarithmic interval requires the sum of
the first derivatives in the phase plane to exceed every fixed
multiple of the reciprocal return radius. -/
public theorem large_mass (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d : 0 < δ) (l : 1 < L) (A : ℝ) (u : 1 ≤ T) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n, L^(n-k)*‖critical k c‖ ≤ A →
      (1+δ)*proximity c n ≤ proximity c k → T < ‖critical k c‖*mass c (n-k) := by
  obtain ⟨C,v,H⟩ := early_root s b d
  let U := 2*C*T
  have o : 1 ≤ U := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) v) u
  have p := one_pos.trans_le o
  have y := one_pos.trans l
  have v₀ : 1 ≤ U^2*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ o) b
  obtain ⟨j,G⟩ := eventually_atTop.mp (subexponential s f v₀ l (U*A))
  obtain ⟨j₀,_,V⟩ := (Finset.range (j+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_add_one)
  have J := norm_pos_iff.mpr (s.no_center j₀)
  filter_upwards [subexponential s f b l A,Span.Retreat.shrinking s b
    (half_pos (div_pos J p))] with k P Y h n N D
  have W := norm_pos_iff.mpr (s.no_center k)
  have E : n-k < k := by
    by_contra! g
    exact (P h).not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l.le g) W.le).trans N)
  obtain ⟨i,I,z,Z,R⟩ := H h (by omega) D
  by_contra! M
  obtain ⟨m,F,X⟩ := root_forces (one_pos.trans_le u) v W R Z
    ((mul_le_mul_of_nonneg_left (mass_mono c I) W.le).trans M)
  change ‖critical m c‖ ≤ U*‖critical k c‖ at X
  have E₀ : j ≤ m := by
    by_contra! g
    have q := V m (Finset.mem_range.mpr (by omega))
    exact (q.trans X).not_gt ((lt_div_iff₀' p).mp ((Y h).trans_lt (half_lt_self (div_pos J p))))
  have S := G m E₀ (Subperiod.inherited h (by omega) X)
  have B₀ := mul_le_mul (pow_le_pow_right₀ l.le (F.trans I.le)) X
    (norm_nonneg _) (pow_nonneg y.le (n-k))
  linarith only [B₀,S,mul_le_mul_of_nonneg_left N p.le]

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
