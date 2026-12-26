module

public import MandelbrotArea.OmitRunMove
public import MandelbrotArea.OmitRunStage
public import MandelbrotArea.OmitRunWitness
public import MandelbrotArea.OmitRunRest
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
# A single test for all omitted departures at a marked point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}
  {Y : Side S} {E' : Passage S} {τ ξ η : C(I,ℂ)} {m j u k₀ N : ℕ}
  {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ : ℝ}

/-- A common physical density tests every nonperipheral departure at
one inverse mark outside the prescribed projected classes. -/
public theorem AtStage.departure_cost (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (i : Fin (m+1)) (a₀ : ℂ) (R : Set (Lane B × Bool)) :
    ∃ V, StripCost V ((2:ℝ)^N * volume.real (B.rest i R)) ∧
      ∀ L J τ, CappedRun B (P ∘ quad x)^[j] L J τ →
        B.departure i R x P j a₀ τ → Tested V L J := by
  have p : (0:ℝ) < 1/4 := by norm_num
  have q : (1:ℝ)/4 < 1/2 := by norm_num
  obtain ⟨V,v,l⟩ := h.free_test d e z b apart i a₀ R p q
  refine ⟨V,v,fun _ _ τ a w => ?_⟩
  have t : (P ∘ quad x)^[j] (τ 0) = B.chart i 0 := by rw [w.1,w.2.1]
  obtain ⟨X,Y,G,k,f,g⟩ := a.witness d.cycle e apart t p q
  have ne : X ≠ Y := (g.peripheral_iff f apart p q d.cycle d.pos e).not.mp w.2.2.1
  obtain ⟨E,H,o,m₀,t₀⟩ := g.normalize f k ne
  have u₀ := Passage.avoids_of_departure (E := E) w ((t₀.project m₀ apart q.le).byEnds p q)
  have s₀ := t₀.fromMark m₀
  rw [w.1,o] at s₀
  have test := (l _ s₀).restrict (Passage.free_subset o u₀)
  rw [← o] at test
  exact a.tested E t₀ m₀ apart p q d.cycle d.pos e test
    (Or.inl (JoinedIn.refl t₀.horizontal.2.2))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
