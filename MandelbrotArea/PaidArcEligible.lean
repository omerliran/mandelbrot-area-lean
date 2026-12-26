module

public import MandelbrotArea.PaidArcBasic

/-!
# The terminal component of an aligned strip arc is eligible
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {j : Idx} {x : ℂ} {n : ℕ}
  {P F G : ℂ → ℂ} {K T : Set ℂ} {R : ℝ}
  {η : C(I,ℂ)} {ζ : I → ℂ} {t₀ : I}

public theorem StripArc.eligible (f : StripArc B j (quad x)^[n] η ζ)
    (b : ∀ u, (quad x)^[n] (η u) ∈ ball 0 R)
    (g : AnchoredBand B j x n P R)
    (d : Recovered x n P K G F)
    (p₀ : ∀ u, η u ∈ K) (w₀ : t₀ ∈ Ioo 0 1)
    (v₀ : G (η t₀) = g.Γ (ζ t₀))
    (q₀ : PuncturedLayout B (punctured (rawPost x n) R) P)
    (k₀ : T ∈ B.lifted P) (u₀ : G (η 1) ∈ T)
    (a₁ : (quad x)^[n] (η 1) ∈ B.island j) : g.eligible T := by
  let L := G ∘ η
  have c : Continuous L := d.lift.cont.comp_continuous η.continuous p₀
  have into : ∀ t, L t ∈ disk := fun t => d.lift.into (p₀ t)
  have proj : ∀ t, P (L t) = (quad x)^[n] (η t) := fun t => d.lift.proj _ (p₀ t)
  have bound : MapsTo (P ∘ L) (Ioo 0 1) (ball 0 R) := by
    intro t _
    rw [comp_apply, proj]
    exact b t
  have eq : EqOn (B.strip j ∘ ζ) (P ∘ L) (Ioo 0 1) :=
    fun t ht => (f.projects ht).trans (proj t).symm
  have along := g.lift.match_path g.pos g.proj (rawPost_finite _ _) c into bound
    f.cont f.into eq w₀ v₀
  have last : P (L 1) ∈ B.island j := by rwa [proj]
  refine ⟨L 1, g.room.at_one g.pos g.lift c ⟨into 1, last⟩ ?_, q₀.through k₀ u₀ last⟩
  filter_upwards [f.finish g.ε g.room.pos, Ioo_mem_nhdsLT (show (0:I) < 1 from zero_lt_one)]
    with t ht m
  exact ⟨ζ t, ht, (along m).symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
