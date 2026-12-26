module

public import MandelbrotArea.SewContactJump
public import MandelbrotArea.SewContactPropagate
public import MandelbrotArea.SewContactNear
public import MandelbrotArea.SewContactSet
public import MandelbrotArea.SewContactClear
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
# Contracting an entire connector after its center is filled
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
  {Q : ℝ → ℂ → Prop} {s₁ s₂ : ℝ}

/-- A whole connector contracts when its only contact mark is
forgotten. The argument passes to all contact times by compactness.
It never concatenates infinitely many paths. -/
public theorem Connector.contract (u : Connector f p cL α β a)
    (k : M.Finite) (i : K ⊆ M) (na : a ∉ K)
    (d : CutPiece K M D L α β a a) :
    Same K (d.path cL f p i) (ContinuousMap.const I a) := by
  let H := connectorHits M D L α β a
  obtain ⟨compact,least,last⟩ := u.hits
  let pre (s : ℝ) (w : s ∈ H) := d.prefix w.1 w.2
  let good (s : ℝ) := ∀ w : s ∈ H,
    Same K ((pre s w).path cL f p i) (ContinuousMap.const I a)
  have step (s : ℝ) (v : s ∈ H) (t : ℝ) (w : t ∈ H) (b : s ≤ t)
      (h : ∀ g : CutPiece K M D L s t a a,
        Same K (g.path cL f p i) (ContinuousMap.const I a)) :
      good s ↔ good t := by
    have g := d.between v.1 w.1 b v.2 w.2
    have m := (pre s v).unchanged g (pre t w) na (h g)
    exact ⟨fun r _ => m.trans (r v),fun r _ => m.symm.trans (r w)⟩
  obtain ⟨ε,pos,near⟩ := f.contract_near p cL k u.left.mark i na
  have base : good α := fun w => near α α (pre α w) (by simpa using pos)
  have all : ∀ s ∈ H, good s := by
    refine propagate_short compact least base pos ?_ ?_
    · intro s v t w b h
      exact step s v t w b (fun g => near s t g h)
    intro s v t w b h
    exact (step s v t w b.le
      (u.contract_gap k i na v.1.1 w.1.2 (u.gap k v w b h))).mp
  exact all β last last

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
