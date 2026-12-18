module

public import MandelbrotArea.SurgeryEarlySplitReturn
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
# A gain constrains the complementary return through the preceding precritical scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace EarlySplit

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
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open WideFlat Gap.ContactsAtScale

public lemma complementary (h : Schottky.clear c R (i+1+j))
    (u : Punctures.Core c R r D H) (v : a ∈ closedBall c r)
    (z : critical (i+1+j) a = 0) (b : 1 ≤ B)
    (l : ℓ < j) (w : (quad c)^[ℓ] y = 0)
    (k : ∀ x ∈ zeros c j, dist y c ≤ B*dist x c) :
    dist y c ≤ Punctures.cost H (Punctures.cost H B)*‖critical i c‖^2 := by
  have p := dist_nonneg.trans (mem_closedBall.mp v)
  have t := mem_closedBall_self (x:=c) p
  have a' : (quad a)^[j] (critical (i+1) a) = 0 := by rw [critical_split,z]
  obtain ⟨F,f,d⟩ := Punctures.extend h (u.inside v) (by omega : j ≤ i+1+j) a'
  obtain ⟨G,g,o⟩ := Punctures.extend h (u.inside t) (by omega : ℓ ≤ i+1+j) w
  have h₀ : Schottky.clear c R (j+1) :=
    fun x e m L ↦ h x e m (by omega)
  have m : dist (G c) c ≤ B*dist (F c) c := by
    rw [o]
    exact k _ ⟨j,le_rfl,f.ends _ (u.inside t)⟩
  have n := Span.compare_roots h₀ u l.le le_rfl g f t v b m
  rw [d,square_distance] at n
  have r₀ := Rescaling.carry_orbit u v t (cost_one b H) analyticOnNhd_id analyticOnNhd_id
    g.ana (fun x y k l ↦ by rw [← critical_eq]; exact h x y k l)
    (g.ne h (by omega)) g.ends (by omega : i+1+ℓ < i+1+j)
  simp only [sqsize,← critical_eq,o] at r₀
  exact r₀.lower n

public theorem complementary_gain (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c y : ℂ} {n i j ℓ : ℕ},
      c ∉ attracting → δ ≤ Contacts.gain c n → i+1+j = n →
      ℓ < j → (quad c)^[ℓ] y = 0 → (∀ x ∈ zeros c j, dist y c ≤ B*dist x c) →
        dist y c ≤ C*‖critical i c‖^2 := by
  refine ⟨Punctures.cost (2/δ) (Punctures.cost (2/δ) B),cost_one (cost_one b _) _,?_⟩
  rintro c y n i j ℓ s e rfl l w k
  let n := i+1+j
  let R := proximity c (n-1)
  let a := (central (closest c n)).val
  have h : Schottky.clear c R n := by
    unfold R
    have r := gap_clear c (n-1)
    rwa [Nat.sub_add_cancel (by unfold n;omega : 1 ≤ n)] at r
  have d : dist a c = proximity c n := dist_comm _ _
  have z : critical n a = 0 := by
    have t := (central_hit (closest c n)).hit
    have E : period (closest c n) = n+1 := (gap_at_gain s (p.trans_le e)).1
    rwa [E,Nat.add_sub_cancel] at t
  have v : (1+δ)*dist a c ≤ R := by
    rw [d,add_comm]
    exact (le_div_iff₀ (proximity_pos s n)).mp (le_sub_iff_add_le.mp e)
  have u : Punctures.Core c R (dist a c) (δ*dist a c) (2/δ) :=
    ⟨mul_pos p (d.symm ▸ proximity_pos s n),by linarith only [v],le_of_eq (by field_simp)⟩
  exact complementary h u (mem_closedBall.mpr le_rfl) z b l w k

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
