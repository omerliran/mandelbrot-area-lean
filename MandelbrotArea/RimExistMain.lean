module

public import MandelbrotArea.RimExistPath
public import MandelbrotArea.RimExistTogether
public import MandelbrotArea.RimExistStage
public import MandelbrotArea.RimExistSheet
public import MandelbrotArea.RimExistAnalytic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# An actual open segment has a regular physical lift through both maps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}
  {v : I → ℂ} {t t₀ t₁ : I}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {k₀ : ℕ}

/-- Solve the two lifting problems on open domains. The target lift
and the physical sheet are matched at a single interior time. -/
public theorem rim_lift_exists (c : Cycles m x P) (e : S.marks = labels m x)
    (p : MapsTo ((P ∘ quad x)^[j] ∘ η) (Ioo 0 1) S.region) :
    ∃ G v, RimLift S (P ∘ quad x)^[j] G η v := by
  obtain ⟨v,a,b,k⟩ := S.open_lift _ η (push_cont x P j) p
  obtain ⟨t,w⟩ := nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  obtain ⟨G,d,l⟩ := sheet_exists c e (b w) (k t w).symm
  exact ⟨G,v,d.along c e a b k w l⟩

public theorem AtStage.marks_eq
    (a : ∀ i, B.chart i 0 = (quad x)^[i.val] 0) : B.marks = labels m x := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,(a i).symm⟩
  rintro ⟨i,p,rfl⟩
  exact ⟨⟨i,Nat.lt_succ_of_le p⟩,a _⟩

/-- On the actual open exterior the same disk sheet lifts the pushed
map and the true polynomial and is regular holomorphic. -/
public theorem AtStage.rim_lift (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock r b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (p : u+j ≤ 8*(m+1))
    (q : MapsTo ((quad x)^[j] ∘ η) (Ioo 0 1) B.region) :
    ∃ G v, RimLift B (P ∘ quad x)^[j] G η v ∧
      RimLift B (quad x)^[j] G η v ∧
      AnalyticOnNhd ℂ G disk ∧ ∀ z ∈ disk, deriv G z ≠ 0 := by
  obtain ⟨f,g,k⟩ := h.exterior d e p
  have s : MapsTo ((P ∘ quad x)^[j] ∘ η) (Ioo 0 1) B.region := by
    intro t l
    change η t ∈ (P ∘ quad x)^[j] ⁻¹' B.region
    rw [g]
    exact q l
  obtain ⟨G,v,a⟩ := rim_lift_exists d.cycle e s
  have b := a.sheet.change f
  exact ⟨G,v,a,⟨b,a.cont,a.inside,a.along⟩,b.regular k⟩

/-- Actual stage layouts with the exact marked set exist throughout
the range used for the tests. -/
public theorem marked_stage (d : MarkedBlock r b₀ m n x ψ φ s T k₀ P)
    (p : 2 ≤ m) (l : u ≤ 8*(m+1)) :
    ∃ B : Layout (Fin (m+1)), AtStage B x ψ φ s T k₀ u ∧ B.marks = labels m x := by
  obtain ⟨B,h,e⟩ := stage_exists d.block p l
  exact ⟨B,h,AtStage.marks_eq e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
