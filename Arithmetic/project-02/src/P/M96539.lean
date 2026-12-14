import P.M04453
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w145365 (hK : w784177) {L : Type} [Field L] {S : w753444 L} {β : S.w931005} (hβ : β ∈ S.v259673)
    (h : S.val (S.w224517 β).1 ≤ 2) {γ : S.w931005} (hγ : γ ∈ S.v259673) (e : γ.1 = (S.w224517 β).1) :
    γ = S.w224517 β ∨ γ = S.w224517 (S.w278090 β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.w093545.mpr hβ, rfl⟩))

theorem w166509 : w650367 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.w482450
  have hV := hM.tow398337
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.v895175 (S.w224517 β).1 x → x.v494659 0 a) → M.v β.1 a ≤ 1 → M.v (S.w278090 β).1 a ≤ 1 →
      M.v (S.w224517 β).1 a ≤ 1 → ∀ γ : S.w931005, γ.1 = (S.w224517 β).1 → a ∈ M.v129527 γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.v259673
    · rcases w145365 K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.w460929]
    · rwa [S.w104225.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.w294382 (S.w224517 β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.w098248 _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.w098248 i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.w058150 hC.w633397 (x.w133803 hC.w041664 c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.w596665 L _ (M.red (S.w224517 β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.w901253 b.2.1 (M.w873980 β ▸ B _ rfl)
  rw [(hV.w156057 _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.v089108 hC (.inl rfl)).mpr (.inl rfl), hl,
    w877358.w154774 _ hC.w633397 hC.w252861 hC.w041664 hC.w701526] at v
  exact (hV.w978195 hc.le).mp hc (by rw [hl, ← v, map_zero])

end w439130.w902588.w281130
