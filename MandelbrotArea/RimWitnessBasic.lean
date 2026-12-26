module

public import MandelbrotArea.RimLiftMain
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
# Extending fixed rim caps along the actual physical segment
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
  {U' V' : Set ℂ}

public theorem middle_clock (t : I) : (Surface.tipTime 1 t).val = (1+t.val)/4 := by
  change AffineMap.lineMap (1/4:ℝ) (1-1/2) t.val = (1+t.val)/4
  rw [AffineMap.lineMap_apply_ring]
  ring

public theorem middle_clock_inner (t : I) : Surface.tipTime 1 t ∈ Ioo (0:I) 1 :=
  ⟨lt_of_le_of_ne bot_le (tipTime_ne zero_lt_one t).1.symm,
   lt_of_le_of_ne le_top (tipTime_ne zero_lt_one t).2⟩

public theorem middle_clock_cut (t₀ t₁ t : I) :
    timePart (Surface.tipTime 1 t₀) (Surface.tipTime 1 t₁) t = Surface.tipTime 1 (timePart t₀ t₁ t) := by
  apply Subtype.ext
  rw [middle_clock]
  change AffineMap.lineMap (Surface.tipTime 1 t₀).val (Surface.tipTime 1 t₁).val t.val =
    (1+AffineMap.lineMap t₀.val t₁.val t.val)/4
  rw [middle_clock,middle_clock,AffineMap.lineMap_apply_ring,AffineMap.lineMap_apply_ring]
  ring

/-- A short initial part of the middle can be attached to the first
cap when re-cutting the original path. -/
public theorem CapJoin.early (h : CapJoin M U V a b γ η ρ) (s : U ⊆ U')
    (p : t₀ < 1) (k : MapsTo η (Ioc 0 t₀) U') :
    ∀ t ≤ Surface.tipTime 1 t₀, h.path t ∈ U' := by
  intro t ht
  rcases cap_times t with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · exact (h.left_time u).symm ▸ s (h.first.inside u)
  · rw [h.tipTime]
    rcases eq_or_lt_of_le (show 0 ≤ u from bot_le) with rfl|e
    · exact s h.middle.left
    refine k ⟨e,?_⟩
    have b : (Surface.tipTime 1 u).val ≤ (Surface.tipTime 1 t₀).val := ht
    rw [middle_clock,middle_clock] at b
    change u.val ≤ t₀.val
    linarith
  have y : 1-u.val/2 ≤ (Surface.tipTime 1 t₀).val := ht
  rw [middle_clock] at y
  have z : t₀.val < 1 := p
  linarith [u.2.2]

public theorem CapJoin.late (h : CapJoin M U V a b γ η ρ) (s : V ⊆ V')
    (p : 0 < t₁) (k : MapsTo η (Ico t₁ 1) V') :
    ∀ t ≥ Surface.tipTime 1 t₁, h.path t ∈ V' := by
  intro t ht
  rcases cap_times t with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · have y : (Surface.tipTime 1 t₁).val ≤ u.val/4 := ht
    rw [middle_clock] at y
    have z : 0 < t₁.val := p
    linarith [u.2.2]
  · rw [h.tipTime]
    rcases eq_or_lt_of_le (show u ≤ 1 from le_top) with rfl|e
    · exact s h.middle.right
    refine k ⟨?_,e⟩
    have b : (Surface.tipTime 1 t₁).val ≤ (Surface.tipTime 1 u).val := ht
    rw [middle_clock,middle_clock] at b
    change t₁.val ≤ u.val
    linarith
  exact (h.right_time u).symm ▸ s (h.last.inside u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
