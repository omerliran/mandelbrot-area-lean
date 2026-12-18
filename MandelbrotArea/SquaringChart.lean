module

public import MandelbrotArea.InfiniteReturns
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Opening a simple zero by the squaring map

If g maps the disk injectively and g(0)=0, the full preimage of
the image under squaring has a disk chart φ with φ(z)²=g(z²).
The chart is obtained by taking the square root of a nonvanishing
divided difference. The construction also proves injectivity.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma DiskMap.of_bij {f : ℂ → ℂ} {U : Set ℂ}
    (a : AnalyticOnNhd ℂ f disk) (b : BijOn f disk U) : DiskMap f U := by
  refine ⟨a,b,?_⟩
  intro A op sub
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨r,p,l⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hz)
  have e := b.injOn.deriv_ne_zero isOpen_ball (sub hz) (a _ (sub hz))
  have s := l.trans sub
  have h := koebe_quarter' (a.mono s) (b.injOn.mono s)
  have d := norm_pos_iff.mpr e
  exact mem_of_superset (ball_mem_nhds _ (by positivity : 0 < r*‖deriv f z‖/4))
    (h.trans (image_mono l))

public lemma disk_square {z : ℂ} (h : z ∈ disk) : z^2 ∈ disk := by
  rw [disk,mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp h) (by decide)

public lemma disk_unsquare {z : ℂ} (h : z^2 ∈ disk) : z ∈ disk := by
  rw [disk,mem_ball_zero_iff,norm_pow] at h
  exact mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z])

@[expose] public def squarePre (A : Set ℂ) := (fun z : ℂ ↦ z^2) ⁻¹' A

public theorem square_chart {g : ℂ → ℂ} (a : AnalyticOnNhd ℂ g disk)
    (i : InjOn g disk) (z : g 0 = 0) :
    ∃ φ, DiskMap φ (squarePre (g '' disk)) ∧ φ 0 = 0 ∧ ∀ w ∈ disk, (φ w)^2 = g (w^2) := by
  have v : AnalyticOnNhd ℂ (dslope g 0) disk := fun x hx ↦ (a x hx).dslope
  have eq (w : ℂ) : w*dslope g 0 w = g w := by
    simpa [z,smul_eq_mul] using sub_smul_dslope g 0 w
  have nz (x : ℂ) (hx : x ∈ disk) : dslope g 0 x ≠ 0 := by
    by_cases e : x = 0
    · rw [e,dslope_same]
      exact i.deriv_ne_zero isOpen_ball Charts.center_mem (a _ Charts.center_mem)
    intro t
    have k := eq x
    rw [t,mul_zero] at k
    exact e (i hx Charts.center_mem (k.symm.trans z.symm))
  obtain ⟨b,an,_,t⟩ := AnalyticOnNhd.exists_root v nz (by decide : 2 ≠ 0)
  let φ := fun w : ℂ ↦ w*b (w^2)
  have u : AnalyticOnNhd ℂ φ disk := fun x hx ↦
    analyticAt_id.mul ((an _ (disk_square hx)).comp_of_eq (analyticAt_id.fun_pow 2) rfl)
  have e (w : ℂ) (hw : w ∈ disk) : φ w ^ 2 = g (w^2) := by
    rw [show φ w = _ from rfl,mul_pow,← t _ (disk_square hw),eq]
  have odd (w : ℂ) : φ (-w) = -φ w := by simp [φ]
  refine ⟨φ,DiskMap.of_bij u ⟨fun x hx ↦ ⟨x^2,disk_square hx,(e x hx).symm⟩,?_,?_⟩,
    by simp [φ],e⟩
  · intro x hx y hy k
    have m := i (disk_square hx) (disk_square hy)
      ((e _ hx).symm.trans (by rw [k,e y hy]))
    unfold φ at k
    rw [m] at k
    exact mul_right_cancel₀ (show b (y^2) ≠ 0 from fun w ↦
      nz _ (disk_square hy) (by rw [t _ (disk_square hy),w]; norm_num)) k
  · rintro w ⟨y,hy,k⟩
    obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
    have hx := disk_unsquare hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((e x hx).trans k) with l|l
    · exact ⟨x,hx,l⟩
    · exact ⟨-x,Charts.neg_mem hx,by rw [odd,l,neg_neg]⟩

public lemma round_chart {c : ℂ} {R : ℝ} (p : 0 < R) (a : ‖c‖ < R) :
    ∃ ψ, DiskMap ψ (ball 0 R) ∧ ψ 0 = c := by
  let v := c/(R:ℂ)
  have b : ‖v‖ < 1 := by
    rw [show v = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact (div_lt_one p).mpr a
  let ψ := fun z : ℂ ↦ (R:ℂ)*mobius v z
  have m : AnalyticOnNhd ℂ (mobius v) disk :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) b (mem_ball_zero_iff.mp hw)).analyticAt
  have j : AnalyticOnNhd ℂ ψ disk := fun z hz ↦ analyticAt_const.mul (m z hz)
  have k : (R:ℂ) ≠ 0 := by simp [p.ne']
  refine ⟨ψ,DiskMap.of_bij j ⟨?_,?_,?_⟩,by simp [ψ,v,mul_div_cancel₀ _ k]⟩
  · intro z hz
    rw [mem_ball_zero_iff,show ψ z = _ from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le]
    simpa using mul_lt_mul_of_pos_left (norm_mobius_lt_one b (mem_ball_zero_iff.mp hz)) p
  · intro x hx y hy e
    exact injOn_mobius b hx hy (mul_left_cancel₀ k e)
  · intro z hz
    have l : z/(R:ℂ) ∈ disk := by
      rw [disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
      exact (div_lt_one p).mpr (mem_ball_zero_iff.mp hz)
    obtain ⟨w,hw,e⟩ := surjOn_mobius b l
    exact ⟨w,hw,by unfold ψ; rw [e,mul_div_cancel₀ _ k]⟩

end
end MandelbrotArea.Periods.Renorm
