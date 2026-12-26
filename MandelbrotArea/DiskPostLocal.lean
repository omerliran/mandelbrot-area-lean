module

public import MandelbrotArea.DiskPostBasic
import MandelbrotArea.MarkedJoinFiber

/-!
# Localizing a finite target set to one primary disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a : ℂ} {P : ℂ ≃ₜ ℂ} {U : Set ℂ} {m h i k : ℕ}
  {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ} {D : ℂ → Set ℂ}

public theorem Layered.local_count (l : Layered m x P ψ φ s G k h D)
    (c : Cycles m x P) (p : h ≤ 8*(m+1)) (v : a ∈ markSet m x P h)
    (r : i ≤ m) (b : (P ∘ quad x)^[h] a = (quad x)^[i] 0) (f : U.Finite) :
    (D a ∩ ((quad x)^[h] ⁻¹' U)).ncard ≤
      256 * (U ∩ hole m x ψ φ s G k 0 i).ncard := by
  have maps := l.mapsTo_hole (T := quad x) (Or.inl rfl) le_rfl r b
  rw [Nat.sub_self] at maps
  obtain ⟨fin, count⟩ := (l.count h le_rfl).bound c p v
    (f.inter_of_left (hole m x ψ φ s G k 0 i))
  rw [show (2:ℕ)^8 = 256 by decide] at count
  refine (ncard_le_ncard ?_ fin).trans count
  exact fun _ t => ⟨t.1, t.2, maps t.1⟩

public theorem rawBad_finite (x : ℂ) (h : ℕ) : (rawBad x h).Finite :=
  (rawPost_finite x h).preimage' (f := (quad x)^[h])
    (fun y _ => pushed_finite x (Homeomorph.refl ℂ) h y)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
