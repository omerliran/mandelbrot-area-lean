module

public import MandelbrotArea.RealCenters
public import MandelbrotArea.Divisors
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive area occurs at every period

Continue an attracting point in a sufficiently small disk, keeping
all lower fixed-point equations false. Apply this to the real centers.
-/

open Filter Set Metric MeasureTheory Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

public lemma exact_return_nhds {q : ℕ} {a p : ℂ} (hp : (orbit a p q).1 = p)
    (hm : ‖(orbit a p q).2‖ < 1)
    (first : ∀ i, 0 < i → i < q → (orbit a p i).1 ≠ p) : layer q ∈ 𝓝 a := by
  have avoid : ∀ᶠ y : ℂ × ℂ in 𝓝 (a,p),
      ∀ i ∈ Ioo 0 q, (orbit y.1 y.2 i).1 ≠ y.2 := by
    rw [eventually_all_finite (finite_Ioo _ _)]
    intro i hi
    exact (isOpen_ne_fun (continuous_orbit i).fst continuous_snd).eventually_mem
      (first i hi.1 hi.2)
  obtain ⟨s,hs,avoid'⟩ := nhds_basis_closedBall.eventually_iff.mp avoid
  obtain ⟨k,hk,hk1,R,hR,good⟩ := trapping_disk le_rfl hp hm
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  have cont : Continuous (fun c : ℂ ↦ (orbit c p q).1) :=
    (continuous_orbit q).fst.comp (continuous_id.prodMk continuous_const)
  have shift : ∀ᶠ c in 𝓝 a, (orbit c p q).1 ∈ ball p ((1-k)*r) :=
    cont.continuousAt.eventually (by
      simp only [hp]
      exact ball_mem_nhds _ (mul_pos (sub_pos.mpr hk1) hr))
  change ∀ᶠ c in 𝓝 a, c ∈ layer q
  filter_upwards [closedBall_mem_nhds a hs,good,shift] with c hc hg hcp
  have sub : closedBall p r ⊆ closedBall p R := closedBall_subset_closedBall (min_le_right _ _)
  have lip (x) (hx : x ∈ closedBall p r) (y) (hy : y ∈ closedBall p r) :=
    hg.2 x (sub hx) y (sub hy)
  have maps : MapsTo ((quad c)^[q]) (closedBall p r) (closedBall p r) := by
    intro z hz
    rw [mem_closedBall]
    apply (dist_triangle _ ((quad c)^[q] p) _).trans
    rw [distance_eq]
    rw [mem_ball,(state c p q).1] at hcp
    linarith [mul_le_mul (lip z hz p (mem_closedBall_self hr.le)) (mem_closedBall.mp hz)
      dist_nonneg hk.le]
  obtain ⟨x,hx,fix,mult⟩ := contraction_in_disk le_rfl hk hk1 hr maps lip
  have testq : c ∈ test q := ⟨x,fix,mult⟩
  have pos : 0 < q := by
    obtain ⟨_,h⟩ := mem_test.mp testq
    exact h.pos
  have attr : Attracts c x q := ⟨pos,(state c x q).1.symm.trans fix,_,(state c x q).2,mult⟩
  refine mem_layer.mpr ⟨testq,?_⟩
  intro i hi h
  obtain ⟨y,hy⟩ := mem_test.mp h
  have near : (c,x) ∈ closedBall (a,p) s := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hc) ((mem_closedBall.mp hx).trans (min_le_left _ _))
  exact avoid' near i ⟨hy.pos,hi⟩ ((state c x i).1.trans (hy.fixes attr))

public theorem isOpen_layer (q : ℕ) : IsOpen (layer q) := by
  rw [isOpen_iff_mem_nhds]
  intro c hc
  obtain ⟨p,hp⟩ := mem_test.mp hc.1
  obtain ⟨μ,d,hm⟩ := hp.derivative
  refine exact_return_nhds ((state _ _ _).1.trans hp.fix)
    (by rwa [(state _ _ _).2.unique d]) ?_
  intro i hi lt h
  have pp : IsPeriodicPt (quad c) i p := (state c p i).1.symm.trans h
  have dvd := pp.minimalPeriod_dvd
  rw [layer_minimal hc hp] at dvd
  exact lt.not_ge (Nat.le_of_dvd hi dvd)

public theorem layer_nonempty {q : ℕ} (hq : 0 < q) : (layer q).Nonempty := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨x,hx,ne⟩ := real_center n
  have zero : (orbit (x:ℂ) 0 (n+1)).2 = 0 := by
    rw [← secant_diag, secant_shift]
    simp
  have h := exact_return_nhds ((state (x:ℂ) 0 (n+1)).1.trans
    ((zero_start (x:ℂ) n).trans hx)) (by simp [zero])
  refine ⟨x,mem_of_mem_nhds (h ?_)⟩
  rintro (_|i) hi lt
  · omega
  rw [(state _ _ _).1,zero_start]
  exact ne i (by omega)

public theorem layer_pos {q : ℕ} (hq : 0 < q) : 0 < volume.real (layer q) :=
  ENNReal.toReal_pos ((isOpen_layer q).measure_pos volume (layer_nonempty hq)).ne'
    (measure_ne_top_of_subset (sdiff_subset.trans (test_subset q)) Interior.finite_M)

end
end MandelbrotArea.Periods
