module

public import MandelbrotArea.RimReturnPlaneSeparatorTrace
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
# Following zeros near a visit with a weak neighbor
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

/-- The nearby visit may be the visit itself. -/
@[expose] public def NearWeak (c : ℂ) (k i : ℕ) (θ : ℝ) : Prop :=
  ∃ h ≤ k, ‖dyn c (h+1)‖ ≤ θ ∧ dist (critical h c) (critical i c) ≤ θ*‖critical k c‖

public lemma NearWeak.self (t : i ≤ k) (x : ‖dyn c (i+1)‖ ≤ θ) : NearWeak c k i θ :=
  ⟨i,t,x,by rw [dist_self];exact mul_nonneg ((norm_nonneg _).trans x) (norm_nonneg _)⟩

public lemma NearWeak.mono (h : NearWeak c k i θ) (u : θ ≤ ε) : NearWeak c k i ε := by
  obtain ⟨j,l,x,d⟩ := h
  exact ⟨j,l,x.trans u,d.trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))⟩

/-- Trace a center back to the indicated orbit point using a possibly
different weak visit to select the auxiliary moving preimage. -/
public theorem trace_near (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, ∀ {i h : ℕ} {a : ℂ}, Shielded c k B →
      i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ → NearWeak c k i θ →
      0 < h → h ≤ k+1 → a ∈ closedBall c (α*proximity c k) → critical (i+h) a = 0 →
      ∃ x, (quad c)^[h] x = 0 ∧ dist x (critical i c) < ε*‖critical k c‖ := by
  have t₀ := one_pos.trans_le t
  let τ := ε/2/(T+1)
  have v : 0 < τ := by unfold τ;positivity
  obtain ⟨η,g,Q⟩ := pulls_close (2*α/(1-α)) v
  obtain ⟨D,D₀,F⟩ := follow s f b p q g
  let d := min D (min 1 (ε/2))
  have r : 0 < d := by unfold d;positivity
  have j : d ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have l : d ≤ ε/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨K,H,G⟩ := weak_zeros s b (show 1 ≤ T+1 by linarith only [t]) (half_pos r)
  obtain ⟨θ,o,V⟩ := G 1
  refine ⟨min θ (d/2),lt_min o (half_pos r),?_⟩
  filter_upwards [F (show 1 ≤ T+1 by linarith only [t]) (one_pos.trans_le H)] with k A
  intro i h a y I W E P U M J
  have R := norm_nonneg (critical k c)
  obtain ⟨i₀,I₁,E₁,V₀⟩ := E
  have V₁ := V₀.trans (mul_le_mul_of_nonneg_right (min_le_right ..) R)
  have W₀ : ‖critical i₀ c‖ ≤ (T+1)*‖critical k c‖ := by
    rw [dist_eq_norm] at V₁
    linarith only [W,V₁,norm_sub_norm_le (critical i₀ c) (critical i c),
      mul_le_mul_of_nonneg_right j R,R]
  obtain ⟨m,n,_,z,B₀,L₀,N⟩ := V y I₁ W₀ (E₁.trans (min_le_left ..))
  have L : dist z (critical i c) < d*‖critical k c‖ := by
    linarith only [L₀,V₁,dist_triangle z (critical i₀ c) (critical i c)]
  have C : ‖z‖ ≤ (T+1)*‖critical k c‖ := by
    rw [dist_eq_norm] at L
    linarith only [L,W,norm_sub_norm_le z (critical i c),mul_le_mul_of_nonneg_right j R]
  obtain ⟨Z,X,Z₀,S⟩ := A y (Nat.succ_pos _) (n.trans I₁) B₀ N C
  have S₀ := S _ I (L.le.trans (mul_le_mul_of_nonneg_right (min_le_left ..) R)) _ M
  have B₁ := slice_core s k q
  rw [one_mul] at B₁
  have O := gap_clear c k
  rw [← critical_split] at J
  obtain ⟨Y,Y₁,Y₀⟩ := Punctures.extend O (B₁.inside M) U J
  rw [← Y₀] at S₀
  have R₁ := proximity_pos s.exceptional_mem.2 k
  have K₀ := Q O Y₁ X U (by omega) P (Nat.succ_pos _) B₁ (mul_pos p R₁).le M S₀
  rw [Z₀] at K₀
  have a₁ : τ*‖z‖ ≤ ε/2*‖critical k c‖ := by
    apply (mul_le_mul_of_nonneg_left C v.le).trans
    rw [← mul_assoc,show τ*(T+1) = ε/2 from div_mul_cancel₀ _ (by positivity)]
  refine ⟨Y c,Y₁.ends c (mem_ball_self R₁),?_⟩
  linarith only [dist_triangle_left (Y c) (critical i c) z,K₀,a₁,L,
    mul_le_mul_of_nonneg_right l R]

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
