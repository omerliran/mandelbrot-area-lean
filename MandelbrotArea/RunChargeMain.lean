module

public import MandelbrotArea.RunChargePassage
public import MandelbrotArea.RunChargeLanes
public import MandelbrotArea.RunChargeTransfer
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
# A shared short test or a pair of lane labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}
  {S : Layout (Fin (m+1))} {u₀ : ℕ} {α₀ : Fin (m+1) → ℝ}
  {J₀ : Set ℝ} {θ : ℝ}

public theorem AtStage.cost_of_passage (t : AtStage S x ψ φ s G k u₀)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (e : S.marks = labels m x) (u : u₀+j ≤ 8*(m+1))
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (R : Passage S) (v : PhysicalSheet S (P ∘ quad x)^[j] C)
    (w : FullClass (P ∘ quad x)^[j] C R.start R.finish (1/4) γ) :
    RunCost S x P j γ (R.span+2) := by
  obtain ⟨V,r,b⟩ := t.single_cost z e u a R v w (by norm_num) (by norm_num)
  rw [e] at b
  exact ⟨V,r,fun _ _ _ c h => b _ _ _ c (.inl h)⟩

/-- A significant gap has either a common test costing eight or less,
or simultaneous original and later lane labels. Its physical cost is
then bounded by the span of the later lane plus the two end units. -/
public theorem Significant.cost_or_lanes
    (v : Significant S (P ∘ quad x)^[j] L J₀ γ)
    (t : AtStage S x ψ φ s G k u₀)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (e : S.marks = labels m x) (u : u₀+j ≤ 8*(m+1))
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (b : ThinEnds B S α₀ ε) (r : ε ≤ 1/100) :
    RunCost S x P j γ 8 ∨
      (∃ l : Lane B × Bool, Lane.carries l ((projectPath x P)^[j] γ)) ∧
      ∃ l : Lane S × Bool, Lane.carries l ((projectPath x P)^[j] γ) ∧
        RunCost S x P j γ (l.1.rep.span+2) := by
  obtain ⟨R,g,w,y⟩ := v.passage z.cycle z.pos e a
  have cost := t.cost_of_passage z e u a R w y
  rcases le_total R.span 6 with short | large
  · exact .inl (cost.mono (by linarith))
  have m := (y.project w a (by norm_num)).byEnds (by norm_num) (by norm_num)
  obtain ⟨base,l,c,t⟩ := b.long_lanes r R m large
  exact .inr ⟨base,l,c,by rwa [t]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
