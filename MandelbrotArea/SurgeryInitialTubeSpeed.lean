module

public import MandelbrotArea.SurgeryInitialTubeRelative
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
# Control of every earlier derivative using a fixed initial fraction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InitialTube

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

public structure Start (c : ℂ) (n m : ℕ) (d K A B : ℝ) : Prop where
  pos : 0 < d
  safe : ∀ z ∈ zeros c n, d ≤ K*dist z c
  slope : ‖dyn c n‖^2*d ≤ A
  initial : Initial c n m B

public lemma Start.large (h : Start c n m d K A B) (s : c ∉ attracting)
    (l : i < n) (z : Suffix c n i 1)
    (u : 10^60*‖critical n c‖ < ‖critical i c‖) :
    ‖dyn c i‖^2*d ≤ 10^120*A := by
  have q := z.derivative (no_short_of_out s n) l u
  have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q 2) h.pos.le
  linarith only [g,h.slope,mul_nonneg (sq_nonneg ‖dyn c i‖) h.pos.le]

public lemma Start.scale (h : Start c n m d K A B) (b : 1 ≤ K) :
    ∃ L : ℝ, PhaseTube.Scale c n d K L :=
  ⟨max 1 (‖critical n c‖^2/d),h.pos,b,le_max_left _ _,h.safe,
    (div_le_iff₀ h.pos).mp (le_max_right _ _)⟩

public theorem derivative (N : ℕ) (b : 1 ≤ K) (A : ℝ) (a : 1 ≤ B)
    (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {n m i : ℕ} {d : ℝ}, Start c n m d K A B →
      c ∉ attracting → n ≤ N*m → i < n →
      c ∈ PhaseTube.region c n T η d → x ∈ PhaseTube.region c n T η d →
      Growth.Crossing (PhaseTube.region c n T η d) (η/8*d) c x →
      d*Rescaling.speed c i x ≤ C := by
  let ε := η/8
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨W,w,V⟩ := PhaseTube.ordering
  obtain ⟨J,G⟩ := capacity T p
  obtain ⟨M,u,H⟩ := PhaseTube.floor b t q r
  obtain ⟨L,j,R⟩ := relative N a (by norm_num : (1:ℝ) ≤ 10^60)
    (by linarith only [t] : 1 ≤ T+1) (half_pos q) (by linarith only [r])
  obtain ⟨C₀,a₀,E⟩ := ratio p j G
  obtain ⟨C₁,_,F⟩ := PhaseTube.log_bound p (10^120*A) u G
  obtain ⟨C₂,_,Q⟩ := PhaseTube.mark p w G
  refine ⟨max C₀ (max C₁ C₂),a₀.trans (le_max_left _ _),?_⟩
  intro c x n m i d h s D l o U g
  have y := h.pos
  have Z (z) (v : z ∈ PhaseTube.region c n T η d) (w) (e : w ∈ ball z (2*(ε*d))) :
      w ∈ PhaseTube.region c n (T+1) (η/2) d :=
    PhaseTube.enlarge r y v (by unfold ε at e; linarith only [mem_ball.mp e,mul_pos q y])
  rcases le_or_gt ‖critical i c‖ (10^60*‖critical n c‖) with X|X
  · apply le_trans _ (le_max_left _ _)
    apply E y (fun _ e ↦ e.1) U g (iterate_entire c i)
    · rw [← critical_eq]
      exact norm_pos_iff.mpr (LocalSize.no_zero s i)
    intro z v w e
    rw [← critical_eq]
    exact R s y D h.initial l X (Z _ v _ e)
  apply le_trans _ (le_max_right _ _)
  by_cases P : Radial c n i W
  · obtain ⟨_,Y⟩ := h.scale b
    apply le_trans _ (le_max_left _ _)
    apply F y (fun _ e ↦ e.1) o g (iterate_entire c i)
    · intro z v w e
      exact H Y s l (PhaseTube.enlarge r y v (by unfold ε at e;linarith only [mem_ball.mp e]))
    · intro z v w e
      rw [(state c w i).2.deriv]
      exact unramified fun _ a ↦ PhaseTube.free y (half_pos q) (Z _ v _ e) (a.trans l)
    rw [(state c c i).2.deriv]
    exact h.large s l (V s P) X
  unfold Radial at P
  push Not at P
  obtain ⟨a,w,L,E,D,R⟩ := P
  have w₀ : w ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero] at R
    exact (norm_pos_iff.mpr (LocalSize.no_zero s i)).not_ge R
  apply le_trans _ (le_max_right _ _)
  apply Q y (fun _ e ↦ e.1) U g (iterate_entire c i) _ w₀
  · rwa [← critical_eq]
  · rwa [← critical_eq]
  intro v V w' e
  have Y := Z _ V _ e
  refine ⟨PhaseTube.free y (half_pos q) Y l,?_⟩
  intro e
  apply PhaseTube.free y (half_pos q) Y (show a+i < n by omega)
  rw [iterate_add_apply,e,E]

end InitialTube

end
end MandelbrotArea.Periods.Surgery
