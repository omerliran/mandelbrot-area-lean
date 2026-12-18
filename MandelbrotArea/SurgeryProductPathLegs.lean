module

public import MandelbrotArea.SurgeryProductPathCarry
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
# Uniformly injective prefixes along one fixed corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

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
open ResidualProduct

@[expose] public def Station (c : ℂ) (n m : ℕ) (K η d α ε : ℝ) :=
  ∀ z, Crossing (lane c n K η d) (ε*d) c z →
    InjOn ((quad c)^[m]) (ball z (α*d))

public theorem legs (K : ℝ) (p : 0 < ι) (a : 0 < ε) (q : ι ≤ η) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧
      ∀ {c z : ℂ} {d : ℝ} {m j n : ℕ}, j+m ≤ n → 0 < d → c ∈ lane c n K η d →
        Station c n m K η d ι ε → Crossing (lane c n K η d) (γ*d) c z →
        Leg ((quad c)^[m]) c z {z | Earlier c j z} C ι d := by
  obtain ⟨C,γ,u,h,t,H⟩ := ResidualProduct.compare K p a
  refine ⟨C,γ,u,h,?_⟩
  intro c z d m j n k v e I w
  obtain ⟨s,r,l⟩ := H v e (fun _ m ↦ m.1) w (iterate_entire c m) I
  refine ⟨s,r,l,I _ (w.enlarge (mul_le_mul_of_nonneg_right t v.le)),?_⟩
  rintro y m' ⟨i,f,g⟩
  rw [← iterate_add_apply] at g
  have J := (inside e w).2 y (show Earlier c n y from ⟨i+m,by omega,g⟩)
  rw [dist_comm] at J
  exact (mem_ball.mp m').not_ge ((mul_le_mul_of_nonneg_right q v.le).trans J)

end ProductPath

end
end MandelbrotArea.Periods.Surgery
