module

public import MandelbrotArea.SurgeryTwiceWindow
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A holomorphic function with boundedly many exceptional contacts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Twice

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Windows Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

namespace Window
variable (h₀ : Window c H m δ q)
include h₀

public theorem level (u : Earlier c m z) :
    ∃ F, FewHits F c ((1+δ)*dist c (central H).val) q ∧
      Omits F c (dist c (central H).val/2) ∧ F (central H).val = 1 ∧
      F c*(z-c) = z-critical (period H) c := by
  obtain ⟨i,l,b⟩ := u
  let d := dist c (central H).val
  let R := (1+δ)*d
  have e : 0 < d := center_dist_pos h₀.outside H
  have o : d < R := lt_mul_of_one_lt_left e (by linarith only [h₀.pos])
  have a : 0 < R := e.trans o
  have v : i ≤ period H-1 := by have := h₀.short; omega
  obtain ⟨g,G,rfl⟩ := moving h₀.initial v b a
  obtain ⟨F,t,w,x,y⟩ := ratio v h₀.initial G
  rw [Nat.sub_add_cancel (period_pos H)] at w y
  have A : (central H).val ∈ ball c R := by rw [mem_ball,dist_comm];exact o
  have U : ball c (d/2) ⊆ ball c R := ball_subset_ball (by linarith only [o,e])
  have P : period H-1 < period H+m := by have := period_pos H;omega
  have Q : period H+i < period H+m := by omega
  refine ⟨F,⟨t,?_⟩,⟨t.mono U,fun _ j r ↦ h₀.core _ j _ Q (y _ (U j) r),
    fun _ j r ↦ h₀.core _ j _ P ((x _ (U j)).mp r)⟩,
    (x _ A).mpr (central_hit H).hit,w c (mem_ball_self a)⟩
  obtain ⟨I,k,f⟩ := h₀.counted
  refine ⟨I.image (fun D ↦ (central D).val),Finset.card_image_le.trans k,?_⟩
  intro ξ h z
  have Y : ∃ j < period H+m, critical j ξ = 0 := by
    rcases z with z|z
    · exact ⟨_,Q,y ξ h z⟩
    exact ⟨_,P,(x ξ h).mp z⟩
  obtain ⟨j,j',r⟩ := Y
  obtain ⟨D,rfl,D'⟩ := LocalSize.hit r
  rw [mem_ball,dist_comm] at h
  exact Finset.mem_image_of_mem _ (f D ((Nat.le_of_dvd (Nat.succ_pos _) D').trans j') h)

end Window

end Twice

end
end MandelbrotArea.Periods.Surgery
