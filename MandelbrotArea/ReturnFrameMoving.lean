module

public import MandelbrotArea.ReturnFrameBasic
public import MandelbrotArea.ReturnFrameMovingLimit
public import MandelbrotArea.ReturnFrameShrinkLimit
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Convergence of charts for a moving pointed return

The limiting source lift has the same images of centered subdisks and
the same derivative norm as the specified restriction of the source.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}
variable {t : ℝ}

/-- The nearby parameters admit charts converging along the prescribed
ultrafilter, with the limiting subdisk images and derivatives determined
by the original frame. -/
public theorem converging_lifts (u : Ultrafilter ι) (h : Strict b m n x ψ φ)
    (p : 0 < t) (q : t < 1) (l : Tendsto X (u : Filter ι) (𝓝 x)) :
    ∃ (P Q : ι → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ᶠ i in (u : Filter ι), DiskMap (P i) (P i '' disk) ∧ DiskMap (Q i) (Q i '' disk) ∧
        P i 0 = 0 ∧ ∀ w ∈ disk, normalized m (X i) (P i w) = Q i (w^2)) ∧
      TendstoLocallyUniformlyOn P g (u : Filter ι) disk ∧
      TendstoLocallyUniformlyOn Q (shrink φ (t^2)) (u : Filter ι) disk ∧
      Tendsto (fun i => ‖deriv (P i) 0‖) (u : Filter ι) (𝓝 (t * ‖deriv ψ 0‖)) ∧
      Tendsto (fun i => ‖deriv (Q i) 0‖) (u : Filter ι) (𝓝 (t^2 * ‖deriv φ 0‖)) ∧
      DiskMap g (g '' disk) ∧ ∀ r ≤ 1, g '' ball 0 r = ψ '' ball 0 (t*r) := by
  have p₂ := sq_pos_of_pos p
  have q₂ : t^2 < 1 := pow_lt_one₀ p.le q (by decide)
  obtain ⟨P,g,a,c,d,an,z,e⟩ := moving_limits u h p₂ q₂ l
  obtain ⟨s,bg,v⟩ := lift_identification h.base an p q z e
  rw [bg] at d
  let Q (i : ι) := moving m φ (t^2) x (X i)
  refine ⟨P,Q,g,a.mono (fun i k ↦ ⟨k.1,moving_disk h.base.target p₂ q₂ m x (X i),k.2⟩),
    c,moving_converges m φ (t^2) l,d,?_,s,v⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ ?_)
  change t^2 * ‖deriv φ 0‖ = ‖deriv (fun w ↦ shrink φ (t^2) w +
    ((mark m 1).eval (X i) - (mark m 1).eval x)) 0‖
  rw [deriv_add_const,shrink_norm h.base.target.analytic p₂]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
