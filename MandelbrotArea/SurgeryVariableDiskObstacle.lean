module

public import MandelbrotArea.SurgeryVariableDiskTransfer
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
# A unique obstructing value under a common target radius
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

public lemma obstacle (h : Wide c q (L^2)) (o : 0 < L)
    (p : 0 < R) (v : R ≤ (1/1024)*L^2/4096)
    (e : Attached c x z q L (1/1024))
    (w : ¬Backward.Inverse c ((quad c)^[q] z) z q R) :
    ∃ i < q, Close c x q i (L^2) ∧ dist (critical i c) ((quad c)^[q] z) < R := by
  have P := sq_pos_of_pos o
  by_contra! A
  have Z : ∀ j ≤ q, Backward.Inverse c ((quad c)^[q] z) ((quad c)^[q-j] z) j R := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Backward.trivial_inverse _ p
    | succ j ih =>
      intro l
      obtain ⟨g,F,t⟩ := ih (by omega)
      apply Backward.advance F
      · rw [t,show q-j=q-(j+1)+1 by omega,iterate_succ_apply']
      rintro ⟨a,r,E⟩
      have d := mem_ball.mp (coord_at F r).1
      rw [E,← critical_eq] at d
      have b : dist (critical j c) x ≤ L^2/4096 := by
        linarith only [d,e.value,v,p,dist_triangle (critical j c) ((quad c)^[q] z) x]
      have J : j < q := by omega
      obtain ⟨f,G,m⟩ := Cascade.family p (reduce h (by linarith only [v,P])) j J.le
      have U := Cascade.midpoint F G r (E.trans m.symm)
      rw [m,t] at U
      change dist ((quad c)^[q-j] z) c*‖dyn c j‖ ≤ 514*R at U
      have Q : Close c z q j (L^2) := U.trans (by linarith only [v,P])
      exact d.not_ge (A j J (VariableDisk.transfer h o J e b Q))
  apply w
  simpa only [Nat.sub_self,iterate_zero_apply] using Z q le_rfl

public theorem one (h : Wide c q (L^2)) (o : 0 < L) (x : ℂ) :
    ∃ y, Avoiding c x y q L (1/1024) := by
  by_cases b : ∃ i < q, Close c x q i (L^2)
  · obtain ⟨i,t,A⟩ := b
    refine ⟨critical i c,?_⟩
    intro z R e p v D
    by_contra W
    obtain ⟨j,l,B,G⟩ := obstacle h o p v e W
    rw [VariableDisk.unique h (sq_pos_of_pos o) t l A B] at D
    exact D.not_gt G
  refine ⟨c,?_⟩
  intro z R e p v _
  by_contra W
  obtain ⟨j,l,B,_⟩ := obstacle h o p v e W
  exact b ⟨j,l,B⟩

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
