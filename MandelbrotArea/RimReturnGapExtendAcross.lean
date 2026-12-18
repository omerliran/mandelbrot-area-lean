module

public import MandelbrotArea.RimReturnGapExtendExpand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Propagation of an approximate identity around any unblocked circle
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem around (d : 0 < δ) (u : δ ≤ 1) (a : 0 < α)
    (v : 32768*α ≤ δ) (m : ℕ) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x z : ℂ} {n k q : ℕ} {L η : ℝ} {U : Set ℂ}, Guided c n k L η →
        q ≤ k+1 → (∀ y ∈ U, Free c y q L δ) →
        Circuit.linked U (α*L^2) x m z → Disk c x q L α θ →
          Disk c z q L α ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨ε,e,le_rfl,?_⟩
    intro c x z n k q L η U _ _ _ H D
    exact (show z=x from H).symm ▸ D
  | succ m ih =>
    obtain ⟨b,p,i,B⟩ := expand d u a e
    obtain ⟨θ,t,l,I⟩ := ih p
    refine ⟨θ,t,l.trans i,?_⟩
    intro c x z n k q L η U h j F H D
    rcases H with r|⟨y,Y,E,G⟩
    · exact (I h j F r D).mono i le_rfl
    have A := B h j (F y Y) (I h j F G D)
    intro w m
    apply A w
    rw [mem_closedBall]
    linarith only [mem_closedBall.mp m,E,dist_triangle_right w y z,
      mul_le_mul_of_nonneg_right v (sq_nonneg L)]

public theorem circle (T : ℝ) (d : 0 < δ) (u : δ ≤ 1) (t : 0 < β) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c x : ℂ} {n k q : ℕ} {L η R : ℝ}, Guided c n k L η →
        0 < q → q ≤ k+1 → 0 < R → R ≤ T*L^2 → x ∈ sphere c R →
        Disk c x q L β θ → ∃ j < q, AtRadius c j L R δ := by
  let α := min β (δ/32768)
  have a : 0 < α := by unfold α; positivity
  have b : α ≤ β := min_le_left _ _
  have r : 32768*α ≤ δ := by linarith only [show α ≤ δ/32768 from min_le_right _ _]
  obtain ⟨m,B⟩ := Circuit.reach (2*T/α)
  obtain ⟨θ,p,_,W⟩ := around d u a r m (by norm_num : (0:ℝ)<1/2)
  refine ⟨θ,p,?_⟩
  intro c x n k q L η R H o j v l w D
  have P := H.pos
  by_contra! G
  have F (y) (t : y ∈ sphere c R) : Free c y q L δ := by
    intro i r e
    by_contra! A
    apply G i r
    refine ⟨e,abs_le.mpr ?_⟩
    constructor <;> linarith only [dist_triangle_left y c (critical i c),
      dist_triangle (critical i c) y c,mem_sphere.mp t,A]
  have E (z) (g : z ∈ sphere c R) : dist ((quad c)^[q] z) z ≤ 1/2*L^2 := by
    apply Disk.center _ a
    apply W H j F _ (D.mono le_rfl b)
    apply B (isPreconnected_sphere (by simp) _ _) w g (by positivity)
    intro y e
    rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
    linarith only [mem_sphere.mp e,mem_sphere.mp w,dist_triangle_right y x c,l]
  have X := fill v E (mem_closedBall_self v.le)
  rw [← critical_eq,← Nat.sub_add_cancel o,square_distance] at X
  have Q := pow_le_pow_left₀ P.le (H.earlier (q-1) (by omega)) 2
  linarith only [X,Q,sq_pos_of_pos P]

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
