module

public import MandelbrotArea.OpenCollarBasic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths in a single lifted collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {r : ℝ} {x y : ℂ}

/-- Join the strip coordinates inside the convex band and lift the resulting path. -/
public theorem Side.low_path (X : Side S) (u : r ≤ 1) (l : x ∈ X.lowBand r)
    (m : y ∈ X.lowBand r) :
    ∃ γ : C(I,ℂ), γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ X.lowBand r := by
  have a : X.place x ∈ band r := ⟨(X.orient.to_band l.1).1, l.2⟩
  have b : X.place y ∈ band r := ⟨(X.orient.to_band m.1).1, m.2⟩
  obtain ⟨γ, h⟩ := ((band_convex r).isPathConnected ⟨_, a⟩).joinedIn _ a _ b
  have k (t : I) : γ t ∈ band 1 := band_thin u (h t)
  have c : ContinuousOn X.lift (band 1) := X.orient.unchannel_reg.continuousOn
  refine ⟨⟨X.lift ∘ γ, c.comp_continuous γ.continuous k⟩, ?_, ?_, ?_⟩
  · exact (congrArg X.lift γ.source).trans (X.orient.inverse.1 l.1)
  · exact (congrArg X.lift γ.target).trans (X.orient.inverse.1 m.1)
  · intro t
    refine ⟨X.into (k t), ?_⟩
    change (X.place (X.lift (γ t))).im < r
    rw [X.placed (k t)]
    exact (h t).2

public theorem Side.low_nonempty (X : Side S) (v : 0 < r) : (X.lowBand r).Nonempty := by
  obtain ⟨s, a, b⟩ := exists_between (lt_min v zero_lt_one)
  have i : hline s 0 ∈ band 1 := hline_in ⟨a, b.trans_le (min_le_right _ _)⟩ 0
  refine ⟨X.lift (hline s 0), X.into i, ?_⟩
  rw [X.placed i, hline_im]
  exact b.trans_le (min_le_left _ _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
