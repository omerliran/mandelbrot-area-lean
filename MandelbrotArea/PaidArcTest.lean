module

public import MandelbrotArea.PaidArcShift
public import MandelbrotArea.PaidArcCost
public import MandelbrotArea.PaidArcActive
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Charging a full strip crossing in the common density
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R ε : ℝ} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {Γ : ℂ → ℂ} {j : Idx} {ζ : I → ℂ}
  {F₁ : ℂ → ℂ}
  {a₀ b₀ : ℂ} {η : C(I,ℂ)} {ρ : ℂ → ℝ} {t₀ : I} {k : ℤ}

/-- A period can depend on the point in the open gap. Translating
the sheet in the opposite direction preserves its weight exactly. -/
public theorem HitGap.paid (v₀ : HitGap E B P G J h T M D s r t a₀ b₀)
    (c : ContinuousOn (E.leaf s) (Icc 0 1))
    (l : LiftedLane E B x n (punctured (rawPost x n) R) P G F J i Y)
    (s₀ : s ∈ bufferedBase (E.earlyBase B P G J h T))
    (f : StripArc B j (quad x)^[n] (v₀.gap.arc c) ζ)
    (b₂ : ∀ u, (quad x)^[n] (v₀.gap.arc c u) ∈ ball 0 R)
    (a₁ : (quad x)^[n] (v₀.gap.arc c 1) ∈ B.island j)
    (g : AnchoredBand B j x n P R) (pay : g.pays A h ρ)
    (d : OverStrip B j x n F₁) (e : EqOn (F₁ ∘ ζ) (v₀.gap.arc c) (Ioo 0 1))
    (v₁ : HighDeparture ζ) :
    Tested ρ (E.leaf s) (Ioo r t) := by
  refine f.tested v₁ e v₀.gap.lt (fun _ => rfl) d.map ?_
  intro y m₀
  obtain ⟨k,q⟩ := B.window_shift j (f.into m₀)
  have a₂ := d.shift k
  have h₀ := shiftedInverse_cancel F₁ k (B.width j) (ζ y)
  have b₃ := v₀.active c l s₀ (f.shift k) b₂ a₁ g m₀ q (h₀.trans (e m₀))
  rw [shiftedInverse_weight a₂.map (f.into m₀),← h₀]
  exact pay _ a₂ _ b₃

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
