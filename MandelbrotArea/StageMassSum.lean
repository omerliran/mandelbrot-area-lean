module

public import MandelbrotArea.StageMassRelative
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
# From each initial width to total retained length
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S T : Layout (Fin (m+1))}
variable {ε a : ℝ} {i j : Fin (m+1)}

public theorem FitsStages.total (c : FitsStages r b a ε) (e : ε < 1/4)
    (d : MarkedBlock r b m n x ψ φ s G k P) (p : 2 ≤ m)
    (h : AtStage S x ψ φ s G k 0) (l : u ≤ 8*(m+1))
    (t : AtStage T x ψ φ s G k u) (i : Fin (m+1)) :
    (m+1 : ℕ)*((1-2*ε)^2*S.width i) ≤ 2*∑ j, T.width j := by
  have w := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1))))
    (fun j _ => c.spread e d p h l t i j)
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at w

/-- Evaluate the lower bound on any collection of lanes with
the retained-length estimate. -/
public theorem FitsStages.length (c : FitsStages r b a ε) (e : ε < 1/4)
    (d : MarkedBlock r b m n x ψ φ s G k P) (p : 2 ≤ m)
    (h : AtStage S x ψ φ s G k 0) (l : u ≤ 8*(m+1))
    (t : AtStage T x ψ φ s G k u) [Fintype (Lane T)]
    (w : (∑ j, T.width j) / 2 - 2 * Real.exp π * (m+1 : ℕ) ≤
      ∑ v : Lane T, volume.real v.rep.rectangle) (i : Fin (m+1)) :
    (m+1 : ℕ)*((1-2*ε)^2*S.width i/4 - 2*Real.exp π) ≤
      ∑ v : Lane T, volume.real v.rep.rectangle := by
  apply le_trans _ w
  linarith only [c.total e d p h l t i]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
