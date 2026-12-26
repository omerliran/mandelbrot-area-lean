module

public import MandelbrotArea.DiskPostLocate
public import MandelbrotArea.DiskPostResidues
public import MandelbrotArea.DiskPostLocal
public import MandelbrotArea.DiskPostUnion
public import MandelbrotArea.DiskPostRegular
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
# A period independent bound on points above branch values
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

/-- The raw critical values in one base island are exactly the
images of positive visit times with its residue. -/
public theorem rawPost_in_hole (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (p : i ≤ m) :
    rawPost x (8*(m+1)) ∩ hole m x ψ φ s G k 0 i =
      (fun r : ℕ => (quad x)^[r] 0) ''
        {r : ℕ | (0 < r ∧ r ≤ 8*(m+1)) ∧ r%(m+1) = i} := by
  ext z
  constructor
  · rintro ⟨⟨r,b,rfl⟩,u⟩
    have w := interior_subset (rawPost_location d (h := 0) (r := r) (by simpa using b.2))
    refine ⟨r,⟨b,?_⟩,rfl⟩
    by_contra ne
    exact disjoint_left.mp (d.hole_disjoint
      (Nat.le_of_lt_succ (Nat.mod_lt r (Nat.succ_pos m))) p ne 0 0) w u
  rintro ⟨r,⟨b,e⟩,rfl⟩
  refine ⟨⟨r,b,rfl⟩,?_⟩
  rw [← e]
  exact interior_subset (rawPost_location d (h := 0) (r := r) (by simpa using b.2))

/-- Each base island carries between one and eight distinct values.
No assumption on collisions of raw orbit points is needed. -/
public theorem rawPost_bound (d : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : i ≤ m) :
    let V := rawPost x (8*(m+1)) ∩ hole m x ψ φ s G k 0 i
    1 ≤ V.ncard ∧ V.ncard ≤ 8 := by
  dsimp only
  rw [rawPost_in_hole d p]
  obtain ⟨b,f,t⟩ := rawPost_times p
  exact ⟨(ncard_pos (f.image _)).mpr (b.image _), (ncard_image_le f).trans t⟩

/-- A bound independent of the number of primary islands. -/
public theorem Layered.rawBad_bound (l : Layered m x P ψ φ s G k (8*(m+1)) D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (v : a ∈ markSet m x P (8*(m+1))) :
    (D a ∩ rawBad x (8*(m+1))).ncard ≤ 2048 := by
  obtain ⟨i,r,w⟩ := show (P ∘ quad x)^[8*(m+1)] a ∈ labels m x from v
  have p := l.local_count d.cycle le_rfl v r w.symm (rawPost_finite x (8*(m+1)))
  exact p.trans (Nat.mul_le_mul_left 256 (rawPost_bound d r).2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
