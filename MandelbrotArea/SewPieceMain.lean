module

public import MandelbrotArea.SewPieceGap
public import MandelbrotArea.SewPieceLocal
public import MandelbrotArea.SewPieceLoop
public import MandelbrotArea.SewPieceSplit
public import MandelbrotArea.SewPieceSub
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
# A prefix is unchanged by a peripheral excursion after filling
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

/-- A loop peripheral at a forgotten mark contracts after filling,
even if its original image leaves the small chart. -/
public theorem DiskCollar.contract (d : DiskCollar M D a U C)
    (m : DiskLayer M D) (e : K ⊆ M) (h : a ∉ K) (v : a ∈ M)
    (o : Peripheral M γ) (z : γ 0 = a) :
    Same K γ (ContinuousMap.const I a) := by
  have k := d.chart.diskMap
  have op : IsOpen U := by
    have i := k.openImage disk isOpen_ball Subset.rfl
    rwa [k.bij.image_eq] at i
  have b : U ∈ 𝓝 (γ 0) := by
    rw [z]
    exact op.mem_nhds (d.contains (interior_subset (m.pointed a v).interior))
  obtain ⟨η,t,f⟩ := o U b
  exact (t.shrink e).trans
    (disk_loop_contract k (d.no_kept m e h) f (t.zero.trans z)
      (t.one.trans (o.equal.symm.trans z)))

/-- A prefix is unchanged by an extension which contracts at its
initial, unmarked vertex. -/
public theorem CutPiece.unchanged (d : CutPiece K M D L α τ a y)
    (g : CutPiece K M D L τ β y b) (r : CutPiece K M D L α β a b) (h : y ∉ K)
    (t : Same K (g.path cL f p e) (ContinuousMap.const I y)) :
    Same K (r.path cL f p e) (d.path cL f p e) := by
  have o : d.path cL f p e 1 ∉ K := by rwa [d.one]
  rw [show ContinuousMap.const I y = ContinuousMap.const I (d.path cL f p e 1) from
    congrArg (ContinuousMap.const I) d.one.symm] at t
  have u := d.clear (cL := cL) (f := f) (p := p) (e := e)
  exact (d.split g r h cL f p e).trans
    ((u.refl.splice t _ rfl o).trans (u.pause o))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
