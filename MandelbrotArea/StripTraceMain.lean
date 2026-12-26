module

public import MandelbrotArea.StripTraceCharge
public import MandelbrotArea.StripTraceReal
public import MandelbrotArea.StripTraceChart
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
# Quadratic leaf energy from disjoint physical crossings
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

/-- One genuine crossing paid for by the common squared density V. -/
@[expose] public def Tested (V : ℂ → ℝ) (F : ℝ → ℂ) (J : Set ℝ) : Prop :=
  IsOpen J ∧ ∃ H A Z, StripTest H A V ∧ StripTrace H A F Z J

public theorem RimLift.tested (h : RimLift S Q G η v) (E : Passage S)
    (l : LowStart E.start v) (u : LowFinish E.finish v)
    (q : a ≠ b) (p : ∀ t : I, η t = F (leafTime a b t))
    (m : StripTest (G ∘ E.start.lift) E.testBand V) :
    Tested V F (Ioo (min a b) (max a b)) := by
  obtain ⟨Z,z⟩ := h.trace E l u q p
  exact ⟨isOpen_Ioo,_,_,Z,m,z⟩

public theorem Tested.charge (h : Tested V F J)
    (f : AnalyticOnNhd ℝ F J) (v : ∀ z, 0 ≤ V z)
    (i : IntegrableOn (leafEnergy V F) J) (m : volume J ≠ ⊤) (q : 0 < k) :
    2*k ≤ ∫ y in J, leafEnergy V F y + k^2 := by
  obtain ⟨o,_,_,_,p,c⟩ := h
  exact c.charge o p f v i m q

/-- Distinct disjoint time intervals, even when certified by different
strip charts, force a quadratic cost for one physical leaf. -/
public theorem tested_energy {Λ : Type} [Fintype Λ] (D : Λ → Set ℝ)
    (sub : ∀ i, D i ⊆ Ioo 0 1) (apart : Pairwise (fun i j => Disjoint (D i) (D j)))
    (h : ∀ i, Tested V F (D i)) (f : AnalyticOnNhd ℝ F (Ioo 0 1))
    (v : ∀ z, 0 ≤ V z) (m : IntegrableOn (leafEnergy V F) (Ioo 0 1)) :
    (Fintype.card Λ : ℝ)^2 ≤ ∫ t in Ioo (0:ℝ) 1, leafEnergy V F t := by
  let k : ℝ := Fintype.card Λ
  have n := leafEnergy_nonneg v F
  by_cases z : k = 0
  · change k^2 ≤ _
    rw [z,zero_pow (by decide : 2 ≠ 0)]
    exact integral_nonneg n
  have p : 0 < k := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm z)
  have l : volume (Ioo (0:ℝ) 1) ≠ ⊤ := by simp
  have j : IntegrableOn (fun _ => k^2) (Ioo (0:ℝ) 1) := integrableOn_const l
  let W (y : ℝ) := leafEnergy V F y + k^2
  have i : IntegrableOn W (Ioo 0 1) := m.add j
  have b : ∀ a, 2*k ≤ ∫ y in D a, W y :=
    fun a => (h a).charge (f.mono (sub a)) v (m.mono_set (sub a))
      (ne_top_of_le_ne_top l (measure_mono (sub a))) p
  have t : k*(2*k) ≤ ∫ y in Ioo (0:ℝ) 1, W y := by
    calc k*(2*k) = ∑ _ : Λ, 2*k := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
         _ ≤ ∑ a, ∫ y in D a, W y := Finset.sum_le_sum fun a _ => b a
         _ ≤ _ := by
           rw [← integral_iUnion_fintype (fun a => (h a).1.measurableSet) apart
             (fun a => i.mono_set (sub a))]
           exact setIntegral_mono_set i
             (Eventually.of_forall fun y => add_nonneg (n y) (sq_nonneg _))
             (Eventually.of_forall fun _ a => iUnion_subset sub a)
  unfold W at t
  rw [integral_add m j,setIntegral_const] at t
  have one : volume.real (Ioo (0:ℝ) 1) = 1 := by simp [Measure.real]
  rw [one,one_smul] at t
  change k^2 ≤ _
  linarith only [t]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
