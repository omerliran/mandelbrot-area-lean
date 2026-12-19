module

public import MandelbrotArea.SurgeryFlightWindowWitness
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
# A quadratic approximation from derivative control only
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightWindow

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
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk
open Gap.ContactsAtScale
open TerminalPacking
open QuadTransfer.Bands.Test.Flight
variable {a₀ b₁ β₀ d₀ : ℝ}

public structure Control (c : ℂ) (n : ℕ) (r : ℝ) : Prop where
  radius : 0 < r
  slope : ∀ z ∈ ball c r, ‖mulAt c z n‖ ≤ 2*‖dyn c n‖

public lemma Source.control (Ω : Source c k r R A B δ) : Control c k (R/128) := by
  refine ⟨div_pos Ω.clear.pos (by norm_num),?_⟩
  intro z m
  have G := (Ω.deriv le_rfl m).1
  rw [(state _ _ _).2.deriv] at G
  exact G

/- The estimates of ShapeDisk and ShapeQuadratic use only this derivative control. -/
namespace Control

public lemma slow_deriv (h : Control c n r)
    (v : dist x c < r) (s : 3*dist x c ≤ ε*r) :
    ‖mulAt c x n - dyn c n‖ ≤ ε*‖dyn c n‖ := by
  have k : MapsTo (deriv ((quad c)^[n])) (ball c r) (closedBall (dyn c n) (3*‖dyn c n‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,(state _ _ _).2.deriv]
    apply (norm_sub_le _ _).trans
    have j := h.slope z hz
    change ‖mulAt c z n‖+‖dyn c n‖ ≤ _
    linarith only [j]
  have m : AnalyticOnNhd ℂ ((quad c)^[n]) (ball c r) :=
    (iterate_entire c n).mono (subset_univ _)
  rw [show dyn c n = deriv ((quad c)^[n]) c from (state c c n).2.deriv.symm] at k
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball m.deriv.differentiableOn
    k (mem_ball.mpr v)
  rw [dist_eq_norm,(state _ _ _).2.deriv,(state _ _ _).2.deriv] at d
  apply d.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ h.radius]
  unfold dyn
  linarith only [mul_le_mul_of_nonneg_right s (norm_nonneg (orbit c c n).2)]

public lemma slow_image (h : Control c n r)
    (v : dist x c < r) (s : 3*dist x c ≤ ε*r) :
    ‖(quad c)^[n] x - critical n c - dyn c n*(x-c)‖ ≤ ε*‖dyn c n‖*‖x-c‖ := by
  let G := fun z ↦ (quad c)^[n] z - dyn c n*z
  have m (z : ℂ) : HasDerivAt G (mulAt c z n-dyn c n) z := by
    simpa [mulAt] using ((state c z n).2.fun_sub ((hasDerivAt_id' z).const_mul (dyn c n)))
  have k (z) (hz : z ∈ closedBall c (dist x c)) : ‖deriv G z‖ ≤ ε*‖dyn c n‖ := by
    rw [(m z).deriv]
    exact slow_deriv h ((mem_closedBall.mp hz).trans_lt v)
      (by linarith only [mem_closedBall.mp hz,s])
  have y := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (m z).differentiableAt) k (mem_closedBall_self dist_nonneg)
    (mem_closedBall.mpr le_rfl)
  rw [show G x - G c = (quad c)^[n] x - critical n c - dyn c n*(x-c) by
    unfold G; rw [critical_eq]; ring] at y
  exact y

public lemma square (h : Control c n r) (o : dist (quad c y) c < r)
    (u : 3*dist (quad c y) c ≤ ε*r) :
    ‖dyn c n * (quad c)^[n+1] y - (dyn c n * y)^2 - dyn c n * critical n c‖ ≤
        ε * ‖dyn c n * y‖^2 ∧
    ‖mulAt c y (n+1)-2*(dyn c n * y)‖ ≤ 2*ε*‖dyn c n*y‖ := by
  constructor
  · have s := slow_image h o u
    rw [quad,add_sub_cancel_right,norm_pow] at s
    rw [iterate_succ_apply,quad,
      show dyn c n * (quad c)^[n] (y^2+c) - (dyn c n * y)^2 - dyn c n * critical n c =
        dyn c n * ((quad c)^[n] (y^2+c) - critical n c - dyn c n*y^2) by ring,
      norm_mul,norm_mul]
    linarith only [mul_le_mul_of_nonneg_left s (norm_nonneg (dyn c n))]
  have e : mulAt c y (n+1) = mulAt c (quad c y) n * (2*y) :=
    (state c y (n+1)).2.unique ((state c (quad c y) n).2.comp y (quad_deriv c y))
  rw [e,show mulAt c (quad c y) n * (2*y) - 2*(dyn c n*y) =
    (mulAt c (quad c y) n - dyn c n) * (2*y) by ring,norm_mul,norm_mul,norm_mul,
    Complex.norm_two]
  linarith only [mul_le_mul_of_nonneg_right (slow_deriv h o u) (norm_nonneg y)]

end Control

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
