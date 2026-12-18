module

public import MandelbrotArea.SurgeryGainLagVariation
public import MandelbrotArea.RescaleLabel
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
# Returns to the critical point at all fixed gains outside a null set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace GainLag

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
open LastDisk
open Margins

public theorem towards_zero (s : InfiniteReturns c) (h : ThickAt MandelbrotArea.M c)
    (p : 0 < δ) (e : 0 < ε) :
    ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ‖critical n c‖ < ε := by
  obtain ⟨η,t,F⟩ := variation s h p e
  have b := s.exceptional_mem.2
  filter_upwards [shrink b p t,eventually_ge_atTop 2] with n V l g
  have K : Schottky.clear c ((1+δ)*proximity c n) n := by
    intro x m i j
    exact gap_clear c (n-1) _ (ball_subset_ball (margin b g) m) i (by omega)
  let z := (central (closest c n)).val
  have Y : critical n z = 0 := by
    have j := (central_hit (closest c n)).hit
    rwa [(gap_at_gain b (p.trans_le g)).1,Nat.add_sub_cancel] at j
  have J := F l (proximity_pos b n) (V g) K n le_rfl (by omega) z
    (mem_closedBall.mpr (dist_comm z c).le)
  rwa [Y,dist_zero_left] at J

public theorem tagged {V : Set ℂ} (s : InfiniteReturns c) (h : ThickAt MandelbrotArea.M c)
    (p : 0 < δ) (u : Level c q U V) :
    ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → q ∣ n+1 := by
  obtain ⟨r,t,F⟩ := Rescaling.label_radius s u
  filter_upwards [towards_zero s h p t] with n v g
  exact F n (v g)

open MeasureTheory

public theorem ae :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ‖critical n c‖ < ε := by
  filter_upwards [(ae_restrict_iff' M_measurable).mp (thick_ae MandelbrotArea.M)] with c h
  exact fun s _ _ p e ↦ towards_zero s (h s.exceptional_mem.1) p e

public theorem away_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∃ᶠ n in atTop, δ ≤ Contacts.gain c n ∧ ε ≤ ‖critical n c‖} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [GainLag.ae] with c h
  rintro ⟨s,δ,ε,p,e,v⟩
  obtain ⟨_,⟨g,t⟩,u⟩ := (v.and_eventually (h s δ ε p e)).exists
  exact t.not_gt (u g)

end GainLag

end
end MandelbrotArea.Periods.Surgery
