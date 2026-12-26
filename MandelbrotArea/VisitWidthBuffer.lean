module

public import MandelbrotArea.VisitWidthBasic

/-!
# Buffered prefixes with a common finite pool of targets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {h m n k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))}
  [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}

public theorem SignedLayout.buffer
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x) (z₀ : w.Data l₀ h Y) :
    ∃ K ⊆ w.earlySet h Y l₀, volume.real (w.earlySet h Y l₀) ≤
      volume.real K + 20*(poolLimit h : ℝ) ∧
      ∀ s ∈ K, ∃ t ≤ 1, ∃ V : Set (Set ℂ), V.Finite ∧
        l₀.rep.met B w.proj z₀.forward s t ⊆ V ∧
        h+1 ≤ (l₀.rep.met B w.proj z₀.forward s t).ncard ∧
        ∀ T ∈ V, ∀ r, EarlyHit l₀.rep B w.proj z₀.forward
          (l₀.rep.trimmed (roofExceptions w.roof)) h T s r →
          s ∈ bufferedBase (l₀.rep.earlyBase B w.proj z₀.forward
            (l₀.rep.trimmed (roofExceptions w.roof)) h T) := by
  obtain ⟨V,fin,bound,_,visits⟩ := SignedLayout.visit_pool v d₀ e z₀
  have base : l₀.rep.trimmed (roofExceptions w.roof) ⊆ l₀.rep.baseInterval :=
    fun _ hs => Passage.trimmed_base hs
  have sub : w.earlySet h Y l₀ ⊆ l₀.rep.trimmed (roofExceptions w.roof) := fun _ hs => hs.1
  obtain ⟨K,inc,loss,buf⟩ := l₀.rep.buffer_targets B w.proj z₀.forward h fin bound base sub
  refine ⟨K,inc,loss,fun s hs => ?_⟩
  obtain ⟨t,ht,pool,many,_⟩ := visits s (inc hs).1 (inc hs).2
  exact ⟨t,ht.2,V,fin,pool,many,buf s hs⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
