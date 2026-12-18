module

public import MandelbrotArea.SurgeryTwiceEstimate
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
# A record-free interval when the local center count stays bounded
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

public structure Choice (c : ℂ) (n : ℕ) (H : ↑components) (η : ℝ) (q : ℕ) : Prop where
  outside : c ∉ attracting
  pos : 0 < η
  small : η ≤ 1
  first : Cluster.Nearest c (period H) H
  initial : Schottky.clear c ((1+η)*dist c (central H).val) (period H-1)
  core : Schottky.clear c (dist c (central H).val/2) n
  counted : ∃ I : Finset ↑components, I.card ≤ q ∧
    Covers c n ((1+η)*dist c (central H).val) I

public lemma Choice.window (h : Choice c n H η q) (x : period H ≤ i)
    (l : i ≤ 2*period H) (t : i ≤ n) : Window c H (i-period H) η q := by
  obtain ⟨I,b,f⟩ := h.counted
  refine ⟨h.outside,h.pos,h.small,by omega,h.first,h.initial,?_,I,b,?_⟩
  · exact fun _ v _ r ↦ h.core _ v _ (by omega)
  exact fun _ v ↦ f _ (by omega)

public theorem choose (s : c ∉ attracting) (e : 0 < η) (t : η ≤ 1) (v : δ ≤ 1)
    (k : (1+η)^(q+1) ≤ 1+δ) (h : Cluster.Nearest c n H)
    (I : Finset ↑components) (u : I.card ≤ q)
    (w : Covers c n ((1+δ)*dist c (central H).val) I) :
    ∃ G : ↑components, period G ≤ n ∧
      (1+η)*dist c (central G).val ≤ (1+δ)*dist c (central H).val ∧ Choice c n G η q := by
  have b : Cluster.Nearest c (period H) H := ⟨le_rfl,fun _ t ↦ h.2 _ (t.trans h.1)⟩
  obtain ⟨G,g,y,a,o⟩ := Windows.select e q (I.image period) (Finset.card_image_le.trans u)
    b (mul_le_mul_of_nonneg_right k dist_nonneg)
    (fun F r d ↦ Finset.mem_image_of_mem _ (w F (r.le.trans h.1) d))
  refine ⟨G,y.trans h.1,a,s,e,t,g,o,?_,I,u,fun F r d ↦ w F r (d.trans_le a)⟩
  intro x m i j r
  obtain ⟨F,rfl,d⟩ := LocalSize.hit r
  rw [mem_ball,dist_comm] at m
  have z := h.2 F ((Nat.le_of_dvd (Nat.succ_pos _) d).trans j)
  linarith only [m,z,a,mul_le_mul_of_nonneg_right v (dist_nonneg (x:=c) (y:=(central H).val)),
    mul_pos e (center_dist_pos s G)]

end Twice

end
end MandelbrotArea.Periods.Surgery
