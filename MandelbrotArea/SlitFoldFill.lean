module

public import MandelbrotArea.SlitFoldPaste
public import MandelbrotArea.SlitFoldRim
public import MandelbrotArea.SlitFoldExtension

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fill in a chart inside the uncut domain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}

/-- The folded square boundary is a compact continuum inside the
slit complement. Extend in a single disk chart, retaining all four
prescribed sides. -/
public theorem ChartRoom.compare (cU : ChartRoom U) (u : U ⊆ Mᶜ)
    (d : C(ℂ,ℂ)) (k : MapsTo d Mᶜ U) (a : Horizontal M γ) (b' : Horizontal M η)
    (l : InitialBridge M γ η v A₀) (r' : FinalBridge M γ η w A₁)
    (p : 0 < v) (h : v < w) (q : w < 1) : Same M (d.comp γ) (d.comp η) := by
  let A : C(I,ℂ) := ⟨fun s => A₀ (s,v),l.cont.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,le_rfl⟩)⟩
  let B : C(I,ℂ) := ⟨fun s => A₁ (s,w),r'.cont.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,le_rfl⟩)⟩
  obtain ⟨V,t,g,e⟩ := trimRim.stitch (γ := γ) (η := η) (A := A) (B := B) h
    (l.zero v le_rfl).symm (r'.zero w le_rfl).symm
    (l.one v le_rfl).symm (r'.one w le_rfl).symm
  have safe : MapsTo V (trimRim v w) Mᶜ := by
    rintro ⟨s,t⟩ m
    change (s ∈ ({0,1} : Set I) ∧ t ∈ Icc v w) ∨ (s ∈ univ ∧ t ∈ ({v,w} : Set I)) at m
    simp only [mem_insert_iff,mem_singleton_iff] at m
    rcases m with ⟨rfl|rfl,y⟩|⟨_,rfl|rfl⟩
    · rw [(g _ y).1]
      exact a.2.2.2.2 _ (p.trans_le y.1).ne' (y.2.trans_lt q).ne
    · rw [(g _ y).2]
      exact b'.2.2.2.2 _ (p.trans_le y.1).ne' (y.2.trans_lt q).ne
    · rw [(e _).1]
      exact l.avoid _ _ p.ne' le_rfl
    · rw [(e _).2]
      exact r'.avoid _ _ q.ne le_rfl
  obtain ⟨G,f,j,o⟩ := cU.extend (trimRim.closed _ _) (trimRim.connected h.le)
    (d.continuous.comp_continuousOn t) (k.comp safe)
  refine same_from_middle d (fun _ y => u (k y)) l r' h f (fun z => u (o z)) ?_ ?_
  · intro t y
    exact ⟨(j (show (0,t) ∈ trimRim v w from Or.inl ⟨Or.inl rfl,y⟩)).trans
      (congrArg d (g t y).1),(j (show (1,t) ∈ trimRim v w from Or.inl
        ⟨Or.inr rfl,y⟩)).trans (congrArg d (g t y).2)⟩
  · intro s
    exact ⟨(j (show (s,v) ∈ trimRim v w from Or.inr ⟨mem_univ _,Or.inl rfl⟩)).trans
      (congrArg d (e s).1),(j (show (s,w) ∈ trimRim v w from Or.inr
        ⟨mem_univ _,Or.inr rfl⟩)).trans (congrArg d (e s).2)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
