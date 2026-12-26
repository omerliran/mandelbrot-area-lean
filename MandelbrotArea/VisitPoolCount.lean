module

public import MandelbrotArea.VisitPoolBasic

/-!
# Visit bounds for a stopped prefix realizing a signed record
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {s t : ℝ} {h m n k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ}
  {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))} {c₀ : List C(I,ℂ) × Set ℂ}
  [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}

public theorem SignedLayout.record_bounds
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x) (z₀ : w.Data l₀ h Y) (q : c₀ ∈ z₀.records)
    (j₀ : usesRecord l₀.rep w.frames w.roof z₀.choice z₀.start c₀ s t) :
    let V := l₀.rep.met B w.proj z₀.forward s t
    V.Finite ∧ h+1 ≤ V.ncard ∧ V.ncard ≤ visitLimit (2^8) h := by
  have ret := w.returnsOn v d₀ e (l := l₀) z₀.lift (Passage.trimmed_base j₀.good) j₀.good
  obtain ⟨fin,lo,hi⟩ := j₀.visit_bounds (w.punctured_layout v d₀) (w.disk_match v d₀)
    z₀.lift ret
  rw [z₀.valid] at q
  exact ⟨fin, q.2.2.1.ge.trans lo, hi.trans (Nat.succ_le_of_lt q.2.1)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
