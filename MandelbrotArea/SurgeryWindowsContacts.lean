module

public import MandelbrotArea.SurgeryWindowsStage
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
# Concentrated collisions when young periods stay bounded in number
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Windows

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem contacts (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 ≤ K ∧ ∀ b : ℕ,
      ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
        Young c n ((1+δ)*dist c (central H).val) →
        (∃ I : Finset ℕ, I.card ≤ q ∧ PeriodsIn c n ((1+δ)*dist c (central H).val) I) →
        ∃ G : ↑components, period G ≤ n ∧ n < 2*period G ∧
          (1+η)*dist c (central G).val ≤ (1+δ)*dist c (central H).val ∧
          Stage c G (n-period G) η ∧ SingleDeep.Many c G (n-period G) η K b := by
  obtain ⟨η,d,l,k⟩ := gain p q
  obtain ⟨K,x,f⟩ := forced s w a d l (Nat.succ_pos q)
  refine ⟨η,K,d,l,x,fun b ↦ ?_⟩
  obtain ⟨N,e⟩ := eventually_atTop.1 (f b)
  filter_upwards [eventually_ge_atTop (2*N)] with n z
  rintro u H h y ⟨I,o,r⟩
  obtain ⟨G,j,g,t,S,V⟩ := stage s.2 d v k h I o r y
  exact ⟨G,j,g,t,S,e (period G) (by omega) G _ rfl (by rwa [Nat.add_sub_of_le j]) S V⟩

@[expose] public def Covers (c : ℂ) (n : ℕ) (R : ℝ) (I : Finset ↑components) :=
  ∀ G : ↑components, period G ≤ n → dist c (central G).val < R → G ∈ I

public theorem many (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (p : 0 < δ) (v : δ ≤ 1) (q : ℕ) :
    ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
      Young c n ((1+δ)*dist c (central H).val) →
      ∀ I : Finset ↑components, Covers c n ((1+δ)*dist c (central H).val) I → q < I.card := by
  obtain ⟨η,K,_,_,_,f⟩ := contacts s w a p v q
  filter_upwards [f q] with n g
  intro u H h y I b
  by_contra! e
  obtain ⟨G,t,_,r,_,i,l,F,_,_,_,j,k⟩ := g u H h y
    ⟨I.image period,Finset.card_image_le.trans e,fun D d v ↦ Finset.mem_image_of_mem _ (b D d v)⟩
  apply j
  refine ⟨I.image (fun D ↦ (central D).val),Finset.card_image_le.trans e,?_⟩
  intro x m z
  obtain ⟨D,d,rfl⟩ := k x m z
  rw [mem_ball,dist_comm] at m
  exact Finset.mem_image_of_mem _ (b D (by omega) (m.trans_le r))

end Windows

end
end MandelbrotArea.Periods.Surgery
