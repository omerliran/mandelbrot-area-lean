module

public import MandelbrotArea.RimReturnPlaneSeparatorSafe
public import MandelbrotArea.RimReturnGapNearLabels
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
# One earlier period controls all weak visits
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

/-- The first strong visit within the prescribed scale. The fallback
value is never used when a witness is supplied. -/
@[expose] public def first_strong (c : ℂ) (k : ℕ) (T η : ℝ) :=
  if g : ∃ m : ℕ, ‖critical m c‖ ≤ T*‖critical k c‖ ∧ η ≤ ‖dyn c (m+1)‖ then
    Nat.find g
  else 0

public lemma first_spec (x : ‖critical m c‖ ≤ T*‖critical k c‖)
    (e : η ≤ ‖dyn c (m+1)‖) :
    let j := first_strong c k T η
    j ≤ m ∧ ‖critical j c‖ ≤ T*‖critical k c‖ ∧ η ≤ ‖dyn c (j+1)‖ := by
  have g : ∃ n : ℕ, ‖critical n c‖ ≤ T*‖critical k c‖ ∧ η ≤ ‖dyn c (n+1)‖ := ⟨m,x,e⟩
  simp only [first_strong,dite_eq_left g]
  exact ⟨Nat.find_min' g ⟨x,e⟩,Nat.find_spec g⟩

/-- A common time unit for all weak visits, chosen independently
of the requested number of repetitions. -/
public theorem common_time (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ N : ℕ, ∃ d θ : ℝ, 0 < d ∧ 0 < θ ∧
      ∀ {c : ℂ} {k i : ℕ}, InfiniteReturns c → Shielded c k B → i ≤ k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
        let m := first_strong c k A η
        N*(m+1) ≤ i+1 ∧ ‖critical m c‖ ≤ A*‖critical k c‖ ∧ η ≤ ‖dyn c (m+1)‖ ∧
          ∀ h, 0 < h → h ≤ N*(m+1) → ∀ x, (quad c)^[h] x = 0 →
            d*‖critical k c‖ ≤ dist x (critical i c) := by
  obtain ⟨α,o,a,F⟩ := Extension.base b
  let U := T/α
  have v : 1 ≤ U := (one_le_div o).mpr (a.trans t)
  let κ := 1/(32768*(U^2+1))
  have p : 0 < κ := by unfold κ; positivity
  have w : 32768*κ ≤ 1 := by unfold κ;field_simp;nlinarith only [sq_nonneg U]
  have X : 1024*κ*(U^2+1) ≤ 1 := by unfold κ;field_simp;norm_num
  let A := stretch (1-κ)
  have h : 1 ≤ A := Gap.stretch_one p (by linarith only [w])
  refine ⟨A,κ^3/256,h,by positivity,?_⟩
  intro N
  obtain ⟨d,θ,q,e,H⟩ := safe_radius v p w X N
  refine ⟨d*α,θ,mul_pos q o,e,?_⟩
  intro c k i s B₀ I R E
  have Y : ‖critical i c‖ ≤ U*(α*‖critical k c‖) := by
    rwa [← mul_assoc,show U*α = T from div_mul_cancel₀ _ o.ne']
  obtain ⟨Q,M,J,D⟩ := H (F s.exceptional_mem.2 B₀) s I Y E
  obtain ⟨Q₀,_,V,_,W⟩ := Sweep.NearlyNeutral.bounds (Sweep.NearlyNeutral.mem_periods.mpr J)
  have G := W.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) a) (zero_le_one.trans h))
  have Z : κ^3/256 ≤ ‖dyn c (Q-1+1)‖ := by
    rw [Nat.sub_add_cancel Q₀]
    linarith only [V]
  obtain ⟨j,L,S⟩ := first_spec (T:=A) G Z
  have U₀ := Nat.mul_le_mul_left N (show first_strong c k A (κ^3/256) + 1 ≤ Q by omega)
  refine ⟨U₀.trans M,L,S,?_⟩
  intro l y z x g
  rw [mul_assoc]
  exact D _ y (z.trans U₀) _ g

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
