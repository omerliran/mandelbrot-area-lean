module

public import MandelbrotArea.SurgeryLastDiskShorten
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
# Transfer of the derivative from a separated set of terminal roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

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

public theorem compare (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c x : ℂ} {n : ℕ} {r A : ℝ} {I : Finset ℂ},
      Failure c x n r A → I.card ≤ q →
      (∀ z ∈ ball c (32*r^2), (quad c)^[n] z = 0 → z ∈ I) →
      ‖dyn c n‖ ≤ K*‖deriv ((quad c)^[n]) x‖ := by
  refine ⟨2^Punctures.parts q (localCost q 1),by positivity,?_⟩
  intro c x n r A I h t u
  have o := sq_pos_of_pos h.pos
  obtain ⟨y,e,b⟩ := h.mark
  have a : Punctures.Landing c y n := ⟨e,unramified
    (fun _ l ↦ h.toClear.strict l (by linarith only [b,o] : dist y c ≤ 1000*r^2))⟩
  have G (w) (v : dist w c ≤ r^2) : Punctures.Guard c n (16*r^2) q w := by
    refine ⟨?_,I,t,?_⟩
    · intro i l z m
      exact h.toClear.strict l (by linarith only [mem_ball.mp m,v,dist_triangle z w c,o])
    intro z m
    exact u z (mem_ball.mpr (by linarith only [mem_ball.mp m,v,dist_triangle z w c,o]))
  have E := a.spread (by positivity) (G y b) a.start
    (z:=c) (by rw [dist_comm];linarith only [b,o])
  have V := a.transfer (by positivity) (G c (by rw [dist_self];positivity)) E
    (z:=x) (by rw [dist_comm];linarith only [h.close])
  rw [(state c x n).2.deriv]
  exact V

public theorem guarded (e : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c x : ℂ} {n : ℕ} {r A : ℝ}, Failure c x n r A →
      (∀ y z : ℂ, (quad c)^[n] y = 0 → (quad c)^[n] z = 0 →
        dist y c ≤ 32*r^2 → z ≠ y → η*r^2 ≤ dist z y) →
      ‖dyn c n‖ ≤ K*‖deriv ((quad c)^[n]) x‖ := by
  obtain ⟨N,H⟩ := capacity 32 e
  obtain ⟨K,v,F⟩ := compare N
  refine ⟨K,v,?_⟩
  intro c x n r A h Y
  let S := {z | z ∈ ball c (32*r^2) ∧ (quad c)^[n] z = 0}
  have f : S.Finite := (zeros_finite c n).subset (fun _ t ↦ ⟨n,le_rfl,t.2⟩)
  let I := f.toFinset
  have W (z : I) : z.val ∈ S := f.mem_toFinset.mp z.property
  have t := H (fun i : I ↦ i.val) (a:=c) (sq_pos_of_pos h.pos)
    (fun i ↦ (mem_ball.mp (W i).1).le)
    (fun i j l ↦ Y _ _ (W j).2 (W i).2 (mem_ball.mp (W j).1).le
      (fun t ↦ l (Subtype.ext t)))
  apply F h (I:=I) (by simpa only [Fintype.card_coe] using t)
  exact fun _ a b ↦ f.mem_toFinset.mpr ⟨a,b⟩

end LastDisk

end
end MandelbrotArea.Periods.Surgery
