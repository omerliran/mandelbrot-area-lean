module

public import MandelbrotArea.SurgeryVariableDiskProfile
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
# Counting all visits in one derivative interval with no absolute scale constraint
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep

/-- Count at any positive derivative scale with one constant, independent of
the lower and upper derivative ranges of the entire orbit. -/
public theorem count (s : 1 ≤ T) :
    ∃ M : ℕ, ∀ {c : ℂ} {q : ℕ} {d A : ℝ} {I : Finset ℕ}, 0 < d → Wide c q d → 0 < A →
      (∀ i ∈ I, i ≤ q ∧ dist (critical i c) c ≤ T*d ∧
        A ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 2*A) → I.card ≤ M := by
  obtain ⟨θ,p,W⟩ := separate (zero_lt_one.trans_le s)
  obtain ⟨M,V⟩ := Sweep.compact (show 0 < θ/T by positivity)
  refine ⟨M,?_⟩
  intro c q d A I o h a E
  let R := d/8192/A
  have r : 0 < R := by unfold R; positivity
  have b : R*A = d/8192 := div_mul_cancel₀ _ a.ne'
  have H : Wide c q ((Real.sqrt d)^2) := by rwa [Real.sq_sqrt o.le]
  by_contra! G
  let f := fun i : I ↦ (quad c)^[i.val]
  obtain ⟨i,j,y,D⟩ := V (f:=f) (x:=c) (c:=c) (R:=R) (h:=T*d)
    (by simpa only [Fintype.card_coe] using G) r (by positivity)
    (fun i ↦ iterate_entire _ _) (fun i z l ↦ profile h o (E i i.property).1 r b
      (E i i.property).2.2.2 s (E i i.property).2.1 l)
  have F (i j : I) (l : i.val < j.val) :
      ¬ (∀ z ∈ closedBall c (2*R), dist (f i z) (f j z) ≤ θ/T*(T*d)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have X := W (Real.sqrt_pos.mpr o) H l (E j j.property).1 r (A:=A)
    rw [Real.sq_sqrt o.le] at X
    exact X b (E i i.property).2.2.1 (E i i.property).2.2.2 (E i i.property).2.1
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e ↦ y (Subtype.ext e)) with l|l
  · exact F i j l D
  exact F j i l (fun z r ↦ by rw [dist_comm]; exact D z r)

public theorem floor (s : 1 ≤ T) (x : c ∉ attracting)
    (e : 0 < d) (h : Wide c q d) (l : i ≤ q)
    (a : dist (critical i c) c ≤ T*d) : 1/(128*T) < ‖dyn c i‖ := by
  by_contra! w
  have y := slope_pos h e l
  have z := mul_pos (zero_lt_one.trans_le s) e
  rw [le_div_iff₀ (by positivity)] at w
  have v : 16*(T*d) < rAt c i d := by
    rw [rAt,lt_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right w e.le,e]
  apply x
  refine mem_iUnion.mpr ⟨i,disk_attracts (z:=c) (show 0 < (3/2)*(T*d) by positivity)
    (by linarith only [z] : 3/2*(T*d) < 2*(T*d)) ?_⟩
  intro u m
  have X := mem_ball.mp m
  have G := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (inj h e l) (z:=u) (by linarith only [X,v])).1
  rw [(state c c i).2.deriv,← critical_eq] at G
  change _ ≤ 2*dist u c*‖dyn c i‖ at G
  rw [mem_closedBall]
  linarith only [G,a,dist_triangle ((quad c)^[i] u) (critical i c) c,
    mul_le_mul_of_nonneg_right X.le y.le,mul_le_mul_of_nonneg_right w e.le,
    mul_le_mul_of_nonneg_right s e.le,e]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
