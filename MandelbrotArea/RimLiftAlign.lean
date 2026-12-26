module

public import MandelbrotArea.RimLiftReverse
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
# Uniqueness of lifted sides approached by an open segment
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

/-- Overlapping initial tails cannot correspond to different low sides. -/
public theorem same_low_start
    (p : 0 < t₀) (q : 0 < t₁)
    (h : MapsTo v (Ioo 0 t₀) (X.lowBand r))
    (k : MapsTo v (Ioo 0 t₁) (Y.lowBand s)) (l : r ≤ 1/2) (u : s ≤ 1/2) :
    X = Y := by
  obtain ⟨t,f,g⟩ := exists_between (lt_min p q)
  obtain ⟨a,b⟩ := lt_min_iff.mp g
  exact Side.low_unique le_rfl (X.lowBand_mono l (h ⟨f,a⟩)) (Y.lowBand_mono u (k ⟨f,b⟩))

public theorem LowStart.unique (h : LowStart X v) (k : LowStart Y v) : X = Y := by
  obtain ⟨t,p,f⟩ := h _ (half_pos one_pos)
  obtain ⟨u,q,g⟩ := k _ (half_pos one_pos)
  exact same_low_start p q f g le_rfl le_rfl

public theorem LowFinish.unique (h : LowFinish X v) (k : LowFinish Y v) : X = Y :=
  h.reverse.unique k.reverse

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
