module

public import MandelbrotArea.VisitWidthBasic

/-!
# Disjoint tests for a prefix with buffered first visits
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {W : Set ℂ} {s t : ℝ} {h m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))} {H U : ℂ → ℂ} {i : Fin (m+1)} {J₀ : Set ℝ}
  [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}
  {μ : ℂ → ℝ} {𝒱 : Set (Set ℂ)}

public theorem SignedLayout.prefix_test
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x)
    (g : ∀ j, AnchoredBand B j x (8*(m+1)) w.proj w.radius)
    (pay : ∀ j, (g j).pays A h μ)
    (q : LiftedLane l₀.rep B x (8*(m+1)) (punctured (rawPost x (8*(m+1))) w.radius)
      w.proj U H J₀ i W)
    (s₁ : s ∈ J₀) (p : t ≤ 1) (k₀ : 𝒱.Finite)
    (b₂ : l₀.rep.met B w.proj U s t ⊆ 𝒱)
    (h₀ : h+1 ≤ (l₀.rep.met B w.proj U s t).ncard)
    (buf : ∀ T ∈ 𝒱, ∀ r, EarlyHit l₀.rep B w.proj U J₀ h T s r →
      s ∈ bufferedBase (l₀.rep.earlyBase B w.proj U J₀ h T)) :
    TestCount μ (l₀.rep.leaf s) h := by
  obtain ⟨V, sub, fin, count, hits⟩ := q.select_early s₁ p (k₀.subset b₂) h₀
  refine q.test_targets (w.disk_match v d₀) fin count ?_ ?_
  · intro T ht
    obtain ⟨r, _, first⟩ := hits T ht
    exact ⟨r, first⟩
  · intro T ht r u a b gap
    exact SignedLayout.test_gap v d₀ e g pay q gap (buf T (b₂ (sub ht)) u gap.hit)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
