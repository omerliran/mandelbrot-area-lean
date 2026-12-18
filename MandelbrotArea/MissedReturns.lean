module

public import MandelbrotArea.RankTransfer
public import MandelbrotArea.AreaDisks
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The collections of returns that would have to escape detection
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterPotential
noncomputable section


variable {c : ℂ} {β r δ K : ℝ} {U : ↑components}

open Renorm Renorm.Contraction
variable {i : ℕ} {L θ γ : ℝ}

/-- No center of the matching period is close on the scale of its own area. -/
@[expose] public def Miss (c : ℂ) (i : ℕ) (r : ℝ) :=
  ∀ U : ↑components, period U = i+1 → r < reach c U

public lemma Miss.reject (m : Miss c i r) (h : 72*‖dyn c (i+1)‖ ≤ r) :
    ¬Return.Pass c i := by
  intro p
  obtain ⟨U,w,u⟩ := p.at_parameter
  exact (m U w).not_ge ((le_of_sq_le_sq ((le_score c U).trans u)
    (by positivity : 0 ≤ 72*‖dyn c (i+1)‖)).trans h)

public lemma Miss.reject_probe (m : Miss c i r) (a : ℂ) (p : Return.Pass a i) :
    r < 144*Return.size c a i := by
  obtain ⟨U,t,_,z⟩ := p.locate c
  exact (m U t).trans_le (le_of_sq_le_sq ((le_score c U).trans z)
    (by unfold Return.size; positivity))

/-- A necessary condition on any positive-area family of counterexamples. -/
@[expose] public def RepeatedMiss (c : ℂ) (θ γ K : ℝ) :=
  ∀ L > (0:ℝ), ∀ δ : ℝ, 0 < δ → ∃ ρ, 0 < ρ ∧ ρ ≤ δ ∧
    ∃ I : Finset ℕ, I.Nonempty ∧ ∀ i ∈ I,
      Eligible c i ∧ ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ ∧
      ‖dyn c (i+1)‖ ≤ K*(I.card:ℝ)^θ ∧ Miss c i (L*(I.card:ℝ)^γ)

public theorem obstruction :
    ∃ θ γ K : ℝ, 0 < θ ∧ θ < γ ∧ γ < 1/2 ∧ 0 < K ∧
      ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → RepeatedMiss c θ γ K := by
  obtain ⟨θ,B,p,q,k,u⟩ := rank_annuli
  obtain ⟨γ,l,g⟩ := exists_between q
  have y := p.trans l
  have t : 2 < γ⁻¹ := by
    rw [← one_div,lt_div_iff₀ y]
    linarith
  refine ⟨θ,γ,B*2^θ,p,l,g,by positivity,?_⟩
  filter_upwards [summable t] with c h s L b δ d
  obtain ⟨n,f⟩ := sparse_periods y b h
  obtain ⟨ε,v,r,e⟩ := avoid_finite s d (Finset.range n)
  obtain ⟨ρ,w,j,I,ne,a⟩ := u c s ε v
  have z (i) (m : i ∈ I) : n ≤ i := le_of_not_gt fun x ↦
    (e i (Finset.mem_range.mpr x)).not_ge ((a i m).2.2.1.trans j)
  obtain ⟨J,o,m,G⟩ := f I ne z
  have x : J.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr ne; omega)
  refine ⟨ρ,w,j.trans r,J,x,fun i M ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := a i (o M)
  refine ⟨h₁,h₂,h₃,h₄.trans ?_,fun U z ↦ lt_of_le_of_lt ?_ (G i M U z)⟩
  · rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast m) p.le) k.le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Finset.card_le_card o) y.le) b.le

end
end MandelbrotArea.Periods.CenterPotential
