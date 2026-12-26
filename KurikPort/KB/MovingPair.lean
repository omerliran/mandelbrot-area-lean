module

public import MLC.Transport
public import KB.RateBase

/-!
# Lifting a moving pair over a disk of regular values

A single continuous lift over the product of disks keeps both chosen
preimages on the same sheet. The connected set at the base parameter
is used only there. No dynamical pieces have to move in the parameter.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem moving_pair_lift {U Z : Set ℂ} {c : ℂ} {r : ℝ} {n : ℕ}
    {A B a b : ℂ → ℂ} (ho : IsOpen U) (hc : Convex ℝ U) (h₀ : c ∈ U) (hr : 0 < r)
    (hA : ContinuousOn A U) (hB : ContinuousOn B U)
    (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hea : ∀ u ∈ U, (f u)^[n] (a u) = A u) (heb : ∀ u ∈ U, (f u)^[n] (b u) = B u)
    (hav : ∀ u ∈ U, ∀ i, 1 ≤ i → i ≤ n → (f u)^[i] 0 ∉ ball (A u) r)
    (hclose : ∀ u ∈ U, B u ∈ ball (A u) r)
    (hz : IsPreconnected Z) (hza : a c ∈ Z) (hzb : b c ∈ Z)
    (hmap : MapsTo (f c)^[n] Z (ball (A c) r)) :
    ∀ u ∈ U, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (A u) r) ∧
      LeftInvOn (f u)^[n] G (ball (A u) r) ∧ G (A u) = a u ∧ G (B u) = b u := by
  let W := U ×ˢ ball (0:ℂ) r
  let F := fun w : ℂ × ℂ => A w.1 + w.2
  have hw : (c, (0:ℂ)) ∈ W := ⟨h₀, mem_ball_self hr⟩
  have hu₀ : MapsTo Prod.fst W U := fun _ h => h.1
  have hF : ContinuousOn F W :=
    (hA.comp continuousOn_fst hu₀).add continuousOn_snd
  have hm (w : ℂ × ℂ) (h : w ∈ W) : F w ∈ ball (A w.1) r := by
    unfold F
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp h.2
  obtain ⟨L, hL, hL₀, hLe⟩ := Transport.root_cont (ho.prod isOpen_ball)
    (hc.prod (convex_ball _ _)) continuousOn_fst n hF
    (fun w h i hi hi' e => hav w.1 h.1 i hi hi' (e ▸ hm w h)) hw
    (b := a c) (by simpa only [F, add_zero] using hea c h₀)
  let G := fun u y => L (u, y - A u)
  have lift (u : ℂ) (hu : u ∈ U) (y : ℂ) (hy : y ∈ ball (A u) r) :
      (u, y - A u) ∈ W := ⟨hu, mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hy)⟩
  have cont (u : ℂ) (hu : u ∈ U) : ContinuousOn (G u) (ball (A u) r) :=
    hL.comp (f := fun y => (u, y - A u)) (by fun_prop) (fun y hy => lift u hu y hy)
  have inv (u : ℂ) (hu : u ∈ U) : LeftInvOn (f u)^[n] (G u) (ball (A u) r) := by
    intro y hy
    simpa only [G, F, add_sub_cancel] using hLe _ (lift u hu y hy)
  have hbase : G c (A c) = a c := by simpa only [G, sub_self] using hL₀
  have hpin : EqOn (G c ∘ (f c)^[n]) id Z := by
    have hf : Continuous (f c)^[n] := (show Continuous (f c) by unfold f; fun_prop).iterate _
    refine Transport.root_uniq hz (continuousOn_const (c := c)) n
      ((cont c h₀).comp hf.continuousOn hmap) continuousOn_id ?_ ?_ hza ?_
    · intro z h
      exact inv c h₀ (hmap h)
    · intro z h i hi hi' e
      exact hav c h₀ i hi hi' (by rw [e.symm.trans (inv c h₀ (hmap h))]; exact hmap h)
    · rw [comp_apply, hea c h₀, hbase, id_eq]
  have persist {d D : ℂ → ℂ} (hd : ContinuousOn d U) (hD : ContinuousOn D U)
      (he : ∀ u ∈ U, (f u)^[n] (d u) = D u) (hin : ∀ u ∈ U, D u ∈ ball (A u) r)
      (hp : G c (D c) = d c) : EqOn (fun u => G u (D u)) d U := by
    have ht : ContinuousOn (fun u => G u (D u)) U :=
      hL.comp (f := fun u => (u, D u - A u)) (continuousOn_id.prodMk (hD.sub hA))
        (fun u hu => lift u hu _ (hin u hu))
    refine Transport.root_uniq hc.isPreconnected continuousOn_id n ht hd ?_ ?_ h₀ hp
    · intro u hu
      exact (inv u hu (hin u hu)).trans (he u hu).symm
    · intro u hu i hi hi' e
      exact hav u hu i hi hi' (by
        have eq : (f u)^[i] 0 = D u := e.symm.trans (inv u hu (hin u hu))
        rw [eq]
        exact hin u hu)
  have hbase' : G c (B c) = b c := by
    rw [← heb c h₀]
    exact hpin hzb
  intro u hu
  refine ⟨G u, ?_, inv u hu, persist ha hA hea (fun _ _ => mem_ball_self hr) hbase hu,
    persist hb hB heb hclose hbase' hu⟩
  exact Transport.root_hol isOpen_ball (differentiableOn_const u) n (cont u hu)
    differentiableOn_id (fun _ h => inv u hu h)
    (fun _ h i hi hi' e => hav u hu i hi hi' (e ▸ h))

end MandelbrotArea.Kurik.Rate
