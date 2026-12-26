module

public import MandelbrotArea.ReturnIslandsTurn
public import MandelbrotArea.ReturnIslandsForward
public import MandelbrotArea.ReturnIslandsBase
public import MandelbrotArea.ReturnIslandsRegion
public import MandelbrotArea.ReturnIslandsCenter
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
# The distinguished physical disk and its exact intermediate images
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {m n k u i j : ℕ} {x a z y : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K U V D W : Set ℂ} {H F Q : ℂ → ℂ}

/-- The distinguished physical piece, its full quadratic symmetry
and the unramified part of its return. -/
public structure ReturnPair (S : Layout (Fin (m+1))) (x : ℂ)
    (K : Set ℂ) (h : ℝ) : Prop where
  zero : 0 ∈ K
  conn : IsPreconnected K
  image : (quad x)^[m+1] '' K = S.island 0
  full : quad x ⁻¹' (quad x '' K) = K
  avoid : Disjoint (S.pool 0 h) (rawPost x m)
  clear : Disjoint S.region (rawPost x (m+1))

public theorem AtStage.return_pair (v : AtStage S x ψ φ s G k 0)
    (q : AtStage T x ψ φ s G k (m+1))
    (d : MarkedBlock δ b m n x ψ φ s G k P) (l : h ≤ 1) :
    ReturnPair S x (T.island 0) h := by
  refine ⟨q.contains_zero d,?_,?_,?_,v.pool_avoids d l,
    (v.raw_misses d).mono_right (rawPost_mono _ (by omega))⟩
  · exact (convex_closedBall (0:ℂ) 1).isPreconnected.image (T.chart 0)
      (T.closedChart 0).reg.continuousOn
  · rw [q.last_center]
    exact v.return_image d
  rw [q.last_center]
  have b := d.block.legs.piece_image d.block.frame d.block.slice one_pos d.pos k
  rw [iterate_one] at b
  rw [← b]
  exact d.block.legs.inverse d.block.frame d.block.slice d.pos _

/-- The intermediate image is exactly its physical island both at
the initial stage and at the corresponding pullback stage. -/
public theorem AtStage.intermediate_piece (q : AtStage T x ψ φ s G k (m+1))
    (v : AtStage S x ψ φ s G k 0)
    (d : MarkedBlock δ b m n x ψ φ s G k P) (l : 0 < i) (p : i ≤ m) :
    (quad x)^[i] '' T.island 0 = S.island ⟨i,Nat.lt_succ_of_le p⟩ := by
  rw [q.last_center,v.base_piece]
  exact (d.block.legs.piece_image d.block.frame d.block.slice l p _).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
