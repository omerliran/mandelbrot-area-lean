module

public import MandelbrotArea.StripTraceSpeed
public import MandelbrotArea.StripTraceIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The sharp unit charge for a strip trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {v : I → ℂ} {η : C(I,ℂ)} {F Z : ℝ → ℂ} {V : ℂ → ℝ}
  {A : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {t₀ t₁ : I} {z : ℂ}

public theorem leafEnergy_nonneg (v : ∀ z, 0 ≤ V z) (F : ℝ → ℂ) (t : ℝ) :
    0 ≤ leafEnergy V F t := mul_nonneg (v _) (sq_nonneg _)

/-- Integrating only on compact inner intervals and taking their
displacements up to one gives the full charge on the open segment. -/
public theorem StripTrace.charge (h : StripTrace H A F Z J) (o : IsOpen J)
    (p : StripTest H A V) (f : AnalyticOnNhd ℝ F J)
    (v : ∀ z, 0 ≤ V z) (i : IntegrableOn (leafEnergy V F) J)
    (m : volume J ≠ ⊤) (q : 0 < k) :
    2*k ≤ ∫ y in J, leafEnergy V F y + k^2 := by
  let W (t : ℝ) := leafEnergy V F t + k^2
  have g : IntegrableOn W J := i.add (integrableOn_const m)
  have n : 0 ≤ᵐ[volume.restrict J] W :=
    Eventually.of_forall fun t => add_nonneg (leafEnergy_nonneg v _ _) (sq_nonneg _)
  have b (d : ℝ) (d₀ : 0 < d) (d₁ : d < 1) : 2*k*d ≤ ∫ y in J, W y := by
    obtain ⟨s,t,j,c,a,l⟩ := h.cross d d₀ d₁
    have y (z : ℝ) (hz : z ∈ Icc s t) := h.speed o p f (c hz) (l hz)
    have lower := test_integral j (fun z hz => (y z hz).1) (i.mono_set c)
      (fun z hz => (y z hz).2) q
    rw [a] at lower
    exact lower.trans (setIntegral_mono_set g n (Eventually.of_forall fun _ x => c x))
  change 2*k ≤ ∫ y in J, W y
  by_contra! k'
  have pos : 0 < 2*k := mul_pos zero_lt_two q
  obtain ⟨d,l,t⟩ := exists_between (max_lt (show (0:ℝ) < 1 from one_pos)
    ((div_lt_iff₀ pos).mpr (by rwa [one_mul] : (∫ y in J, W y) < 1*(2*k))))
  obtain ⟨u,w⟩ := max_lt_iff.mp l
  exact (b d u t).not_gt (by rw [mul_comm]; exact (div_lt_iff₀ pos).mp w)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
