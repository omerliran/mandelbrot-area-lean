module

public import MandelbrotArea.SurgeryWideFlatTrim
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
# Propagating near identity assuming only one possible inverse obstruction per disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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

/-- The propagation argument of Extension.expand only needs a single avoided point. -/
public theorem from_avoiding (d : 0 < δ) (u : δ ≤ 1) (t : 0 < γ) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x : ℂ} {q : ℕ} {L : ℝ}, 0 < L →
        (∃ y, Avoiding c x y q L δ) → Extension.Disk c x q L γ θ →
          Extension.Disk c x q L (δ/16384) ε := by
  let α := min (γ/4096) (δ/1073741824)
  have a : 0 < α := by unfold α; positivity
  have b : α ≤ γ/4096 := min_le_left _ _
  have h : α ≤ δ/1073741824 := min_le_right _ _
  obtain ⟨ν,v,l,H⟩ := travel (δ:=δ) a (by linarith only [h,u]) (by linarith only [h,d]) e
  let θ := min α ν
  have r : 0 < θ := by unfold θ; positivity
  have w : θ ≤ ν := min_le_right _ _
  have f : θ ≤ α := min_le_left _ _
  refine ⟨θ,r,w.trans l,?_⟩
  intro c x q L p h₀ X
  have P := mul_pos d (sq_pos_of_pos p)
  have i := mul_pos a (sq_pos_of_pos p)
  have A := mul_le_mul_of_nonneg_right b (sq_nonneg L)
  have B := mul_le_mul_of_nonneg_right h (sq_nonneg L)
  have F := mul_le_mul_of_nonneg_right f (sq_nonneg L)
  obtain ⟨y,Y⟩ := h₀
  obtain ⟨R,G,z,Z,S,K,U,V,M,N⟩ := bridge x y
    (show 0 < 2048*(α*L^2) by positivity) (R:=δ*L^2/8192)
    (by linarith only [B,P])
  have D := mem_sphere.mp Z
  have Q : Attached c x z q L δ := by
    refine ⟨closedBall x (2048*(α*L^2)),(convex_closedBall _ _).isPreconnected,
      mem_closedBall_self (by positivity),mem_closedBall.mpr D.le,?_⟩
    intro j l
    have k := mem_closedBall.mp l
    have T := X j (mem_closedBall.mpr (by linarith only [k,A,i]))
    linarith only [T,k,F,B,P,dist_triangle ((quad c)^[q] j) j x]
  have W : Extension.Disk c z q L α ν := by
    intro j l
    have k := mem_closedBall.mp l
    apply (X j (mem_closedBall.mpr ?_)).trans (mul_le_mul_of_nonneg_right w (sq_nonneg L))
    linarith only [A,k,i,D,dist_triangle j z x]
  intro j m
  apply Extension.fill (x:=x) (R:=R) (by linarith only [P,G]) _
    (mem_closedBall.mpr (by linarith only [G,mem_closedBall.mp m]))
  exact fun _ o ↦ (H p Y Q M N K U (V o) W).center a

public theorem around (d : 0 < δ) (u : δ ≤ 1) (a : 0 < α)
    (v : 32768*α ≤ δ) (m : ℕ) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x z : ℂ} {q : ℕ} {L : ℝ} {U : Set ℂ}, 0 < L →
        (∀ y ∈ U, ∃ w, Avoiding c y w q L δ) →
        Span.Circuit.linked U (α*L^2) x m z → Extension.Disk c x q L α θ →
          Extension.Disk c z q L α ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨ε,e,le_rfl,?_⟩
    intro c x z q L U _ _ H D
    exact (show z=x from H).symm ▸ D
  | succ m ih =>
    obtain ⟨b,p,i,B⟩ := from_avoiding d u a e
    obtain ⟨θ,t,l,I⟩ := ih p
    refine ⟨θ,t,l.trans i,?_⟩
    intro c x z q L U h F H D
    rcases H with r|⟨y,Y,E,G⟩
    · exact (I h F r D).mono i le_rfl
    have A := B h (F y Y) (I h F G D)
    intro w m
    apply A w
    rw [mem_closedBall]
    linarith only [mem_closedBall.mp m,E,dist_triangle_right w y z,
      mul_le_mul_of_nonneg_right v (sq_nonneg L)]

end WideFlat

end
end MandelbrotArea.Periods.Surgery
