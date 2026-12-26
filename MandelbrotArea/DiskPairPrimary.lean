module

public import MandelbrotArea.DiskPairBasic
import MandelbrotArea.FiniteExteriorFibers

/-!
# Prescribed primary charts and their one-step preimages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h i k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}

public theorem primary_chart (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (a : i ≤ m) (p : h ≤ 8*(m+1)) :
    PointedChart (hole m x ψ φ s G k h i) ((quad x)^[i] 0) := by
  have depth : 0+1+(k + turns m i h) ≤ n := by
    have := turns_bound a p
    have := d.block.depth
    omega
  simpa only [PointedChart, hole, zero_mul, zero_add] using
    d.block.legs.pointed d.block.frame d.block.slice a (l := 0) depth

public theorem primary_pair (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (a : i ≤ m) (p : h+1 ≤ 8*(m+1)) :
    DiskPair x P (hole m x ψ φ s G k h ((i+1)%(m+1))) ((quad x)^[(i+1)%(m+1)] 0)
      (hole m x ψ φ s G k (h+1) i) ((quad x)^[i] 0) := by
  have next : (i+1)%(m+1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
  refine ⟨primary_chart d a p, d.cycle.cycle i a, d.forward_hole a h,
    d.push_hole next (Nat.le_of_succ_le p), ?_, ?_⟩
  · intro zero
    have eq : i = 0 := d.cycle.distinct a (Nat.zero_le m) zero
    rw [eq, ← d.pull_central h]
    ext z
    simp only [mem_preimage, quad_even]
  · intro ne
    exact d.opposite (Nat.pos_of_ne_zero (fun eq => ne (by rw [eq, iterate_zero_apply]))) a p

end MandelbrotArea.Periods.Renorm.Coverage.Surface
