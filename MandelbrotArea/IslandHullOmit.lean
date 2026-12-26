module

public import MandelbrotArea.IslandHullBasic

/-!
# Omitted values and local control outside a lifted island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {A B Y : Set ℂ} {P F : ℂ → ℂ} {n : ℕ} {a z x : ℂ}

public theorem AtStage.omitted {m k j : ℕ} {S : Layout (Fin (m+1))}
    {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {b₀ : Sizes} {L : ℂ ≃ₜ ℂ}
    (g : AtStage S x ψ φ s₀ Z k 0)
    (d : MarkedBlock δ b₀ m j x ψ φ s₀ Z k L) (i : Fin (m+1)) (R : ℝ) :
    ∃ a ∈ interior (S.island i), a ∉ punctured (rawPost x (8*(m+1))) R := by
  obtain ⟨⟨a,v⟩,_,u⟩ := g.raw_post d i
  exact ⟨a,u v,fun h => h.2 v.1⟩

public theorem RawSheet.near_side (s : RawSheet a n P F)
    (l : LocalIslands P B) (i : z ∈ islandAt P B x)
    (t : ∀ᶠ w in 𝓝 (F z), w ∉ A → w ∈ Y) (m : MapsTo (quad a)^[n] Y B) :
    ∀ᶠ w in 𝓝 z, w ∉ islandAt P B x → F w ∈ A := by
  have h := (islandAt_sub _ _ _ i).1
  have c := (s.analytic z h).continuousAt
  filter_upwards [open_disk.mem_nhds h,l.stable i,c.eventually t] with w j r u
  intro off
  by_contra e
  apply off
  apply r
  rw [← s.over w j]
  exact m (u e)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
