module

public import KB.Unbounded
public import MLC.LitA
public import MLC.Tun
public import MandelbrotArea.SatelliteOrderMain
public import MandelbrotArea.SimpleDichotomy
public import MandelbrotArea.StationaryRegularity
public import MandelbrotArea.PrimitiveCoverageMain
import Compat.AreaImports

/-!
# Unbounded satellite ratios imply attracting-component coverage

The child mark is periodic at the predecessor time, every meeting of
its translates occurs on that orbit, and deleting the mark leaves a
connected central filled set. This realizes each child as an actual
renormalization. The fixed-prefix and multiplier argument then supplies
arbitrarily weak repelling cycles at the original parameter.
-/

public section
open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical
namespace MandelbrotArea.Periods.Renorm.Coverage
open Envelope Julia
variable {c : ℂ} {U V : Set ℂ} {Q : ℕ → ℕ} {Y Z : ℕ → Set ℂ}

lemma kurik_ql {g : ℂ → ℂ} (h : QuadraticLike g U V) : MLC.HC.QL g U V := by
  obtain ⟨φ, ψ, a, b, z, sq⟩ := h.degree_two
  have v : ψ 0 = g 0 := by
    simpa [z] using (sq 0 (by simp [disk])).symm
  exact ⟨⟨φ, ψ,
    ⟨a.analytic.differentiableOn, a.bij.injOn, a.bij.image_eq, z⟩,
    ⟨b.analytic.differentiableOn, b.bij.injOn, b.bij.image_eq, v⟩,
    sq⟩, h.relatively_compact, h.inside⟩

lemma kurik_all_rep (h : InfiniteReturns c) : MLC.Fib.AllRep c := by
  intro n hn z hz
  change 1 < ‖deriv ((quad c)^[n]) z‖
  rw [(state c z n).2.deriv]
  exact Envelope.all_repelling h hn hz

lemma kurik_mem (h : InfiniteReturns c) : c ∈ MLC.M := by
  have hm := h.exceptional_mem.1
  change Bornology.IsBounded (Set.range fun n : ℕ => (MLC.f c)^[n] 0)
  rw [isBounded_iff_forall_norm_le]
  simp only [Set.forall_mem_range]
  exact hm

lemma SatelliteNest.kurik_period (u : SatelliteNest c Q Y Z) (j : ℕ) :
    Q (j+1) ∈ MLC.renPeriods c := by
  obtain ⟨x, g, _⟩ := u.contact j
  have s := u.level (j+1)
  have lt := u.strict (Nat.lt_succ_self j)
  have hx := g.marked.resolve_left lt.ne
  have xd : x ∈ tile c (Q (j+1)) (Y (j+1)) (Q j) := ⟨x, g.inside, hx⟩
  have unc := u.uncut (j+1) 0 s.pos {x} (by
    intro z hz
    obtain rfl : z = x := hz
    exact ⟨Q j, lt, g.pos.ne, xd⟩)
  rw [tile_zero] at unc
  obtain ⟨a, b, d, e, m, o, t, w, r, v, l⟩ :=
    MLC.Lit.topQL (c := c) (p := Q (j+1)) (kurik_ql s.restriction)
  refine ⟨s.period, Y (j+1), Z (j+1), x, a, b, d, e, m, o, t, w, r, v, l,
    s.connected, g.inside, hx.trans_dvd g.divides, unc, ?_⟩
  intro i k hik hk z hz
  have hi := hik.trans hk
  change z ∈ tile c (Q (j+1)) (Y (j+1)) i ∩ tile c (Q (j+1)) (Y (j+1)) k at hz
  have er := g.residue hi hk hz.1 hz.2
  rw [g.meet s hi hk hik.ne, ite_eq_left er] at hz
  have ez : z = (quad c)^[i % Q j] x := hz
  exact ⟨ez.trans (hx.iterate_mod_apply i), by
    rw [er] at ez
    exact ez.trans (hx.iterate_mod_apply k)⟩

lemma SatelliteNest.unbounded_tail (u : SatelliteNest c Q Y Z)
    (hun : ∀ B : ℕ, ∃ j, B * Q j < Q (j+1)) :
    ∀ B : ℕ, ∃ j, B * Q (j+1) < Q (j+1+1) := by
  intro B
  obtain ⟨j, hj⟩ := hun (max B (Q 1))
  cases j with
  | zero =>
    exact absurd hj (not_lt.mpr ((le_max_right _ _).trans
      (Nat.le_mul_of_pos_right _ (u.level 0).pos)))
  | succ j =>
    exact ⟨j, (Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt hj⟩

lemma kurik_ample_of_weak
    (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ), 0 < n ∧ (MLC.f c)^[n] z = z ∧
      1 < ‖deriv (MLC.f c)^[n] z‖ ∧ ‖deriv (MLC.f c)^[n] z‖ < 1 + ε) :
    Ample c := by
  apply Stationary.ample_of_weak
  intro ε hε
  obtain ⟨n, z, hn, hz, hd⟩ := h ε hε
  change 1 < ‖deriv (quad c)^[n] z‖ ∧ ‖deriv (quad c)^[n] z‖ < 1 + ε at hd
  rw [(state c z n).2.deriv] at hd
  exact ⟨z, n, hn, hz, hd.1, hd.2⟩

lemma SatelliteNest.kurik_contact (u : SatelliteNest c Q Y Z) (j : ℕ) :
    ∃ x ∈ MLC.Tun.Kn c (Q (j+1)), (MLC.f c)^[Q j] x = x := by
  obtain ⟨x, g, _⟩ := u.contact j
  have s := u.level (j+1)
  exact ⟨x, ⟨Y (j+1), Z (j+1), kurik_ql s.restriction, s.critical, s.connected, g.inside⟩,
    g.marked.resolve_left (u.strict (Nat.lt_succ_self j)).ne⟩

/-- The full coverage inequality at the original parameter. Only
unbounded ratios are required, with no rate of divergence. -/
theorem unbounded_satellite_coverage (u : SatelliteNest c Q Y Z)
    (hun : ∀ B : ℕ, ∃ j, B * Q j < Q (j+1)) : Ample c := by
  let y : MLC.M := ⟨c, kurik_mem u.infinite⟩
  exact kurik_ample_of_weak (Kurik.unbounded_contact_cycles
    (c := y) (Q := fun j => Q (j+1)) (fun _ _ h => u.strict (Nat.add_lt_add_right h 1))
    (kurik_all_rep u.infinite) u.kurik_period
    (fun j => u.kurik_contact (j+1)) (u.unbounded_tail hun))

/-- The residual case has a *single* finite bound on all the relative
periods in a consecutive satellite nest. -/
@[expose] def BoundedSatellite (c : ℂ) : Prop :=
  ∃ (Q : ℕ → ℕ) (Y Z : ℕ → Set ℂ) (b : ℕ), SatelliteNest c Q Y Z ∧
    ∀ j, Q (j+1) ≤ b * Q j

theorem remaining_bounded_satellites (h : InfiniteReturns c) (hc : ¬ Ample c) :
    BoundedSatellite c := by
  rcases primitive_or_satellite h with hp | ⟨Q, Y, Z, u⟩
  · exact (hc (Surface.primitive_coverage hp)).elim
  have hn : ¬ ∀ B : ℕ, ∃ j, B * Q j < Q (j+1) :=
    fun hu => hc (unbounded_satellite_coverage u hu)
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  exact ⟨Q, Y, Z, b, u, hb⟩

theorem unbounded_satellite_null :
    volume {c : ℂ | ∃ (Q : ℕ → ℕ) (Y Z : ℕ → Set ℂ), SatelliteNest c Q Y Z ∧
      ∀ B : ℕ, ∃ j, B * Q j < Q (j+1)} = 0 := by
  apply measure_mono_null _ ample_null
  rintro c ⟨Q, Y, Z, u, hun⟩
  exact ⟨u.infinite.exceptional_mem.1, unbounded_satellite_coverage u hun⟩

/-- Exact equality of outer measures, without a measurability assumption. -/
theorem infinite_volume_eq_bounded_satellite :
    volume {c : ℂ | InfiniteReturns c} = volume {c : ℂ | BoundedSatellite c} := by
  apply le_antisymm
  · have sub : {c : ℂ | InfiniteReturns c} ⊆
        {c : ℂ | BoundedSatellite c} ∪ {c : ℂ | c ∈ M ∧ Ample c} := by
      intro c hc
      change InfiniteReturns c at hc
      by_cases h : Ample c
      · exact Or.inr ⟨hc.exceptional_mem.1, h⟩
      · exact Or.inl (remaining_bounded_satellites hc h)
    exact (measure_mono sub).trans ((measure_union_le _ _).trans (by rw [ample_null, add_zero]))
  · apply measure_mono
    rintro c ⟨Q, Y, Z, b, u, _⟩
    exact u.infinite

end MandelbrotArea.Periods.Renorm.Coverage
