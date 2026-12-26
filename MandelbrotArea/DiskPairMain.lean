module

public import MandelbrotArea.DiskPairPredecessor
public import MandelbrotArea.DiskPairPrimary
public import MandelbrotArea.DiskPairSupport
public import MandelbrotArea.DiskPairRoot
public import MandelbrotArea.DiskPairCover
public import MandelbrotArea.DiskPairSigns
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
# One preimage choice preserving the specified primary disks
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

/-- A single choice over b handles both signs of every inverse mark.
For primary b the first sign is fixed by the prescribed primary disk. -/
public theorem disk_pair_exists (d : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : h+1 ≤ 8*(m+1))
    (u : PointedChart Y b)
    (v : ∀ i ≤ m, b = (quad x)^[i] 0 → Y = hole m x ψ φ s G k h i)
    (w : ∀ i ≤ m, b ≠ (quad x)^[i] 0 → Disjoint Y (hole m x ψ φ s G k h i)) :
    ∃ K a, DiskPair x P Y b K a ∧
      ∀ i ≤ m, (P ∘ quad x) ((quad x)^[i] 0) = b →
        a = (quad x)^[i] 0 ∧ K = hole m x ψ φ s G k (h+1) i := by
  by_cases e : b ∈ labels m x
  · obtain ⟨i,t,l⟩ := primary_predecessor d.cycle e
    have y : b = (quad x)^[(i+1)%(m+1)] 0 := l.symm.trans (d.cycle.cycle i t)
    have z := v _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))) y
    refine ⟨hole m x ψ φ s G k (h+1) i,(quad x)^[i] 0,?_,?_⟩
    · rw [z,y]
      exact primary_pair d t p
    intro j r m₀
    obtain rfl := predecessor_unique d.cycle t r (l.trans m₀.symm)
    exact ⟨rfl,rfl⟩
  obtain ⟨f,r,g⟩ := extra_support d (Nat.le_of_succ_le p)
    (fun i t => w i t (fun z => e ⟨i,t,z.symm⟩))
  obtain ⟨K,a,m₀⟩ := u.unramified f r (g _ (interior_subset u.interior))
  refine ⟨K,a,m₀,fun i t m₁ => ?_⟩
  exact (e (m₁ ▸ d.cycle.maps ⟨i,t,rfl⟩)).elim

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
