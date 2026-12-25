import Deform
import MandelbrotArea.CommonDiskEnd

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Gluing
open Renorm Outside Corridor

noncomputable section
variable {a : ℂ} {U V : Set ℂ} {n : ℕ} {r : ℝ}

/-- Only the local regularity of straightening labels is assumed.
The radius of the original family is retained and the selected
parameters need no modification. -/
theorem regular_disk (d : Regularity) (r₀ : 0 < r) (o : IsOpen U) (v : IsOpen V)
    (k : IsCompact (closure U)) (j : closure U ⊆ V)
    (s : ∀ c ∈ ball a r, closure (source (n+1) U V c) ⊆ U ∧
      QuadraticLike ((quad c)^[n+1]) (source (n+1) U V c) V) :
    ∃ χ : ℂ → ℂ,
      (∀ c ∈ ball a r, ∃ H : ℂ ≃ₜ ℂ,
        Principal ((quad c)^[n+1]) (source (n+1) U V c) (χ c) H) ∧
      (∀ T : Set ℂ, volume T = 0 →
        volume {c | c ∈ ball a r ∧ (0:ℂ) ∈ little (n+1) U V c ∧ χ c ∈ T} = 0) := by
  obtain ⟨χ,p,_,_,_,u⟩ := on_disk r₀ (Nat.succ_pos n) o v k j s
  let X := {c | c ∈ ball a r ∧ (0:ℂ) ∈ little (n+1) U V c}
  have t (c) (m : c ∈ X) : Overlap.Covered χ X M c := by
    obtain ⟨h,b⟩ := p c m.1
    obtain ⟨S,R,H,_,_,z,_⟩ := marked (s c m.1).2 b m.2
    have l := isOpen_ball.eventually_mem m.1
    exact Corridor.covered d o v k j (s c m.1).1 (s c m.1).2 m.2
      (l.mono p) (l.mono fun _ h ↦ ⟨fun i ↦ i.2,fun i ↦ ⟨h,i⟩⟩) z
  refine ⟨χ,p,fun T h ↦ measure_mono_null ?_
    (u X (fun _ m ↦ m.1) (fun _ m ↦ m.2) t T h)⟩
  exact fun _ i ↦ ⟨⟨i.1,i.2.1⟩,i.2.2⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.regular_disk
