module

public import MandelbrotArea.SewClockBasic

/-!
# Propagation across the gaps of a compact set of contact times
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {α : ℝ}

public theorem compact_propagate {H : Set ℝ} {P : ℝ → Prop}
    (k : IsCompact H) (l : IsLeast H α) (h : P α)
    (o : ∀ b ∈ H, ∃ V : Set ℝ, IsOpen V ∧ b ∈ V ∧ ∀ d ∈ H ∩ V, (P d ↔ P b))
    (e : ∀ s ∈ H, ∀ t ∈ H, s < t → Disjoint H (Ioo s t) → P s → P t) :
    ∀ s ∈ H, P s := by
  have level (q : Prop) : IsCompact {b ∈ H | P b ↔ q} := by
    refine k.of_isClosed_subset ?_ (fun _ v => v.1)
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    by_cases y : b ∈ H
    · obtain ⟨V, op, m, same⟩ := o b y
      exact ⟨V, fun d md hd => hb ⟨y, (same d ⟨hd.1, md⟩).symm.trans hd.2⟩, op, m⟩
    exact ⟨Hᶜ, fun _ n z => n z.1, k.isClosed.isOpen_compl, y⟩
  have good : IsCompact {b ∈ H | P b} := by simpa using level True
  have bad : IsCompact {b ∈ H | ¬ P b} := by simpa using level False
  intro b hb
  by_contra n
  obtain ⟨t, ⟨ht, nt⟩, first⟩ := bad.exists_isLeast ⟨b, hb, n⟩
  obtain ⟨s, ⟨⟨hs, ps⟩, st⟩, last⟩ :=
    (good.inter_right isClosed_Iic).exists_isGreatest ⟨α, ⟨l.1, h⟩, l.2 ht⟩
  have lt : s < t := lt_of_le_of_ne st (fun eq => nt (eq ▸ ps))
  refine nt (e s hs t ht lt (disjoint_left.mpr ?_) ps)
  intro d hd m
  have pd : P d := by_contra fun nd => m.2.not_ge (first ⟨hd, nd⟩)
  exact m.1.not_ge (last ⟨⟨hd, pd⟩, m.2.le⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
