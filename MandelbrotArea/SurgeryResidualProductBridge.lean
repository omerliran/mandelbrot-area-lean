module

public import MandelbrotArea.SurgeryResidualProductImage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Passing to a shorter iterate along an actual marked path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}

@[expose] public def lane (c : ℂ) (n : ℕ) (K η d : ℝ) :=
  Tube c {z | Earlier c n z} K η d

public structure Bridge (c x : ℂ) (m j : ℕ) (C ι d : ℝ) : Prop where
  endpoint : Leg ((quad c)^[m]) c x {z | Earlier c j z} C ι d
  path : ∀ δ : ℝ, 0 < δ →
    Crossing (Tube (critical m c) {z | Earlier c j z} C (ι/(4*C)) (d*‖dyn c m‖))
      (δ*(d*‖dyn c m‖)) (critical m c) ((quad c)^[m] x)

public theorem bridge (K : ℝ) (p : 0 < ι) (a : 0 < ε) (q : ι ≤ η) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {c x : ℂ} {d : ℝ} {m j : ℕ}, 0 < d → c ∈ lane c (j+m) K η d →
        (∀ δ : ℝ, 0 < δ → Crossing (lane c (j+m) K η d) (δ*d) c x) →
        (∀ z, Crossing (lane c (j+m) K η d) (ε*d) c z →
          InjOn ((quad c)^[m]) (ball z (ι*d))) → Bridge c x m j C ι d := by
  obtain ⟨C,γ,u,h,t,H⟩ := compare K p a
  refine ⟨C,u,?_⟩
  intro c x d m j v e k I
  have b (z) (w : Crossing (lane c (j+m) K η d) (γ*d) c z) :
      Leg ((quad c)^[m]) c z {z | Earlier c j z} C ι d := by
    obtain ⟨s,r,l⟩ := H v e (fun _ m ↦ m.1) w (iterate_entire c m) I
    refine ⟨s,r,l,I _ (w.enlarge (mul_le_mul_of_nonneg_right t v.le)),?_⟩
    rintro y m' ⟨i,f,g⟩
    rw [← iterate_add_apply] at g
    have J := (inside e w).2 y (show Earlier c (j+m) y from ⟨i+m,by omega,g⟩)
    rw [dist_comm] at J
    exact (mem_ball.mp m').not_ge ((mul_le_mul_of_nonneg_right q v.le).trans J)
  refine ⟨b _ (k _ h),?_⟩
  intro δ o
  have r : ‖deriv ((quad c)^[m]) c‖ = ‖dyn c m‖ := by rw [(state _ _ _).2.deriv];rfl
  rw [critical_eq,← r]
  exact image (iterate_entire c m) p v (one_pos.trans_le u) h b k o

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
