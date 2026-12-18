module

public import MandelbrotArea.SurgeryWideFlatAround
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Module.Connected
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
# An iterate cannot be near identity past the last close critical value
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

public theorem circle (s : 1 ≤ T) (d : 0 < δ) (u : δ ≤ 1) (t : 0 < γ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k q : ℕ} {L R : ℝ},
      Trim c k q L T → 0 < q → 0 < R → R ≤ T*L^2 → x ∈ sphere c R →
        Extension.Disk c x q L γ θ → ∃ j ≤ k, AtRadius c j L R δ := by
  let α := min γ (δ/32768)
  have a : 0 < α := by unfold α; positivity
  have b : α ≤ γ := min_le_left _ _
  have r : 32768*α ≤ δ := by linarith only [show α ≤ δ/32768 from min_le_right _ _]
  obtain ⟨m,B⟩ := Span.Circuit.reach (2*T/α)
  obtain ⟨θ,p,_,W⟩ := WideFlat.around d u a r m (by norm_num : (0:ℝ)<1/2)
  refine ⟨θ,p,?_⟩
  intro c x k q L R H o v l w D
  have P := H.core.pos
  by_contra! G
  have F (y) (h : y ∈ sphere c R) : ∃ z, Avoiding c y z q L δ := by
    have Y := (mem_sphere.mp h).trans_le l
    refine H.avoiding ?_ Y u
    intro i j e
    by_contra! A
    apply G i (H.index Y j (A.trans (mul_le_of_le_one_left (sq_nonneg L) u)))
    refine ⟨e,abs_le.mpr ?_⟩
    constructor <;> linarith only [dist_triangle_left y c (critical i c),
      dist_triangle (critical i c) y c,mem_sphere.mp h,A]
  have E (z) (g : z ∈ sphere c R) : dist ((quad c)^[q] z) z ≤ 1/2*L^2 := by
    apply Extension.Disk.center _ a
    apply W P F _ (D.mono le_rfl b)
    apply B (isPreconnected_sphere (by simp) _ _) w g (by positivity)
    intro y e
    rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
    linarith only [mem_sphere.mp e,mem_sphere.mp w,dist_triangle_right y x c,l]
  have X := Extension.fill v E (mem_closedBall_self v.le)
  rw [← critical_eq] at X
  linarith only [X,H.last o s,sq_pos_of_pos P]

/-- The injectivity depth k may be arbitrarily short compared to the period q. -/
public theorem no_disk (s : 1 ≤ T) (a : 0 < α) (e : α ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k q : ℕ} {L : ℝ},
      Trim c k q L T → InfiniteReturns c → 0 < q →
      L^2 ≤ dist x c → dist x c ≤ T*L^2 →
        ¬ Extension.Disk c x q L (α/32) θ := by
  let ρ := 1/(32768*(T+1))
  have p : 0 < ρ := by unfold ρ; positivity
  have q : 32768*ρ ≤ 1 := by unfold ρ;field_simp;linarith only [s]
  have v : 1024*ρ*(T+1) ≤ 1 := by unfold ρ;field_simp;norm_num
  obtain ⟨δ,d,u,K⟩ := not_rich s p q v (show 0 < α/256 by positivity)
  obtain ⟨θ,t,C⟩ := WideFlat.circle s d u (show 0 < α/64 by positivity)
  refine ⟨θ,t,?_⟩
  intro c x k q L H S q₀ V X D
  have P₀ := sq_pos_of_pos H.core.pos
  let ξ := dist x c/L^2-4*(α/256)
  have B : (ξ+4*(α/256))*L^2 = dist x c := by
    unfold ξ
    rw [sub_add_cancel,div_mul_cancel₀ _ P₀.ne']
  have F : ξ+2*(α/256) ≤ T := by
    apply le_of_mul_le_mul_right _ P₀
    linarith only [B,X,mul_pos a P₀]
  apply K H.core S le_rfl (by linarith only [e,s]) F
  intro z i
  let R := (ξ+z*(α/256))*L^2
  have Z := mul_le_mul_of_nonneg_right i.1 (mul_pos a P₀).le
  have Y := mul_le_mul_of_nonneg_right i.2 (mul_pos a P₀).le
  have R₀ : 0 < R := by
    unfold R
    linarith only [Z,B,V,mul_le_mul_of_nonneg_right e P₀.le,P₀]
  have R₁ : R ≤ T*L^2 := by
    unfold R
    linarith only [Y,mul_le_mul_of_nonneg_right F P₀.le]
  obtain ⟨y,o,g⟩ := Extension.inside R₀ (by unfold R;linarith only [Y,B,mul_pos a P₀] : R ≤ dist x c)
  have D' : Extension.Disk c y q L (α/64) θ := by
    intro w' l
    apply D _ (mem_closedBall.mpr ?_)
    unfold R at g
    linarith only [dist_triangle w' y x,g,Z,B,mem_closedBall.mp l,mul_pos a P₀]
  obtain ⟨j,l,O⟩ := C H q₀ R₀ R₁ o D'
  exact ⟨j,l.trans (Nat.le_succ _),O,∅,by simp⟩

end WideFlat

end
end MandelbrotArea.Periods.Surgery
