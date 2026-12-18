module

public import MandelbrotArea.RimReturnChain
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
# Almost the full disk up to the first earlier approach of a preimage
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

/-- An analytic inverse through x on a disk about zero omitting c. -/
@[expose] public def Hidden (c : ℂ) (i : ℕ) (x : ℂ) (L : ℝ) :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 L) ∧ G 0 = x ∧
    ∀ z ∈ ball 0 L, (quad c)^[i] (G z) = z ∧ G z ≠ c

public theorem hidden_of_cover (p : Chart c R i f g) (q : g 0 = x)
    (m : c ∉ g '' disk) (a : ball 0 L ⊆ f '' disk) :
    Hidden c i x L := by
  let T := invFunOn f disk
  have b : DiskMap f (f '' disk) := DiskMap.of_bij p.target.ana
    ⟨mapsTo_image _ _,p.target.inj,surjOn_image _ _⟩
  have y : T 0 = 0 := by
    simpa only [p.base] using b.bij.invOn_invFunOn.1 origin
  refine ⟨g ∘ T,?_,by rw [comp_apply,y,q],?_⟩
  · exact fun z e ↦ (p.source.ana _ (invFunOn_pos (a e)).1).comp (b.inverse _ (a e))
  intro z e
  have h := invFunOn_pos (a e)
  exact ⟨(p.solves _ h.1).trans h.2,fun d ↦ m ⟨_,h.1,d⟩⟩

public theorem retained (p : 0 < R) (t : 0 < r) (u : r < 1)
    (l : 0 ≤ β) (k : β ≤ 1/4) (d : 16 * 10^23 * β < (1-r)^2)
    (c₀ : Carved c R β i x) : Hidden c i x (r*(1024*R)) := by
  obtain ⟨B,f,g,a,b,h,e,v⟩ := c₀
  apply hidden_of_cover h e v
  apply covers_disk (by positivity) t u h.target.ana h.base h.bound
  linarith only [mul_lt_mul_of_pos_left d p,mul_le_mul_of_nonneg_left (a.bound l k) p.le,b]

/-- Without bounded, comparable landings there is an inverse omitting
c up to an arbitrary fixed fraction of the predecessor distance. The
restriction is on the chosen inverse orbit only. -/
public theorem Missing.hidden (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < κ) (t : 0 < r) (u : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L i x}, 0 < L → L < δ → (quad c)^[i] x = 0 →
      (∀ j < i, L ≤ ‖(quad c)^[j] x‖) → κ * L^2 ≤ dist x c → Hidden c i x (r*L) := by
  let β := min (1/4) ((1-r)^2 / 10^26)
  have y := sq_pos_of_pos (sub_pos.mpr u)
  have v : 0 < β := by unfold β; positivity
  have d : 16 * 10^23 * β < (1-r)^2 := by
    linarith only [y,show β ≤ (1-r)^2 / 10^26 from min_le_right _ _]
  obtain ⟨δ,q,w⟩ := a.cut_rim s (lt_min p one_pos) v
  refine ⟨1024*δ,by positivity,?_⟩
  intro L i x z h g l m
  let R := L/1024
  have j : L = 1024*R := by unfold R;ring
  have b : 0 < R := by unfold R;positivity
  have e : R < δ := by linarith only [j,h]
  have f : Away c R i x := fun n hn ↦ by rw [← j];exact l n hn
  have c₁ : min κ 1 * R^2 ≤ dist x c := by
    apply le_trans _ m
    apply mul_le_mul (min_le_left _ _) _ (sq_nonneg _) p.le
    exact pow_le_pow_left₀ b.le (by linarith only [b,j]) _
  rw [j]
  exact retained b t u v.le (min_le_left _ _) d
    (pull_rim (w b e) v.le (min_le_left _ _) (min_le_right _ _) b g f c₁)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
