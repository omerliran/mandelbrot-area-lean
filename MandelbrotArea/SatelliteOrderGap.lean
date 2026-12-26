module

public import MandelbrotArea.SatelliteOrderBasic

/-!
# A uniform multiplier gap on high return levels
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage
open Julia Envelope Fan

/-- If coverage fails, near-neutral marks can only occur at bounded periods.
High return levels exclude every one of these periods. -/
public theorem high_contact_gap :
    ∃ R : ℝ, 1 < R ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬ Ample c →
    ∃ N : ℕ, ∀ {q d : ℕ} {x : ℂ} {U V : Set ℂ}, N ≤ q → Level c q U V →
    x ∈ filled ((quad c)^[q]) U → ExactMark c x d → 0 < d → R ≤ ‖mulAt c x d‖ := by
  obtain ⟨R,D,r,p,_,control⟩ := Stationary.center_control
  refine ⟨R,r,?_⟩
  intro c h a
  have fin : {H : ↑components | dist c (Periods.central H).val ^ 2 * π ≤
      D^2 * volume.real H.val}.Finite := by
    by_contra inf
    exact a (of_infinite (pow_pos p 2) inf)
  obtain ⟨m,b⟩ := (fin.image period).bddAbove
  obtain ⟨N,t⟩ := Envelope.high_periods h m
  refine ⟨N,?_⟩
  intro q d x U V l s u mark dp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  refine le_of_not_gt fun w ↦ ?_
  obtain ⟨H,e,g⟩ := control mark (Envelope.all_repelling h dp mark.1) w
  have z : dist c (Periods.central H).val ≤ D * areaRadius H :=
    g.trans (mul_le_mul_of_nonneg_left (conformal H) p.le)
  have k : dist c (Periods.central H).val ^ 2 * π ≤ D^2 * volume.real H.val := by
    calc
      _ ≤ (D * areaRadius H)^2 * π :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg z _) Real.pi_pos.le
      _ = _ := by rw [mul_pow,mul_assoc,radius_sq]
  have v : x ∈ tower c q U := ⟨0,s.pos,by rw [tile_zero]; exact u⟩
  exact t.self_of_nhds q l U V s x v _ dp (b ⟨H,k,e⟩) mark.1

end MandelbrotArea.Periods.Renorm.Coverage
