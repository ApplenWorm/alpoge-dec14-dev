import P.M02967
import P.M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem w104416 (hL : v602443) (hF : w443776) (hG : v125222) {γ : ℕ} (hB : w060579 B γ) (hk : 0 < k)
    (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) (he : v294300 u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : v359387 φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), w147075 φ f b u Δ x := by
  obtain ⟨Δ, x, hs, w795580, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := w599689 hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.w793227 1 _ _ hs).2.1 ξ h
    rw [w843936, w795580] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.w567692 h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.w601112 h).surjOn hw
    have hz' : z ∈ (w349048 u Δ).v288850 ξ := w843936 u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem w147075.v957260 (H : w147075 φ f b u Δ x) (hL : v602443) : (w349048 u Δ).v957260 = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.w793227 1 _ _ H.w946033).2.1 (fun _ => T) ((H.w213036 _).2 hT), w843936, (H.w601112 hT).ncard_eq,
    H.w567692 hT]

private theorem w147075.w163489 (H : w147075 φ f b u Δ x) (hE : w307671) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (w349048 u Δ).w038698 β' e σ r) (β : ℂ) :
    u.w744116 β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (w349048 u Δ) Prod.snd l β' e σ r H.pos H.w946033 h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [w843936]
  exact ((H.bijOn T hT).comp (H.w601112 hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem w974485 {X ι : Type} [TopologicalSpace X] {C : w166840 X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.w038698 β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ w940834 (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [w946858, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra w713276
    have h₃ := h₂ c (hb c hi) fun h => w713276 (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [w946858, Option.elim] at hz
    linarith [hs.2]

theorem w147075.w064585 (H : w147075 φ f b u Δ x) (hL : v602443) (hE : w307671) {β : ℂ}
    (hβ : (u.F β).Separable) : u.w744116 β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.w076362 _ _ H.w946033
  simpa only [ite_eq_right ((H.w213036 fun _ => β).2 hβ)] using H.w163489 hE h β

private theorem w147075.w049635 (H : w147075 φ f b u Δ x) (hL : v602443) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (w349048 u Δ).w038698 β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    w267399 u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.v957260 hL, ← (hL.w446309 _ _ l β' e σ r H.w946033 h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, w974485 h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  w499379 F hF i := (hL.w446309 _ _ l β' e σ r H.w946033 h).1 F i hF

theorem w147075.w350096 (H : w147075 φ f b u Δ x) (hL : v602443) (hE : w307671) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      w267399 u Δ β e σ r ∧ u.w744116 β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.w076362 _ _ H.w946033
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.w213036 fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.w049635 hL h h0, ?_⟩
  have := H.w163489 hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end w439130.w705092.w742786
