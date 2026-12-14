module
public import P.M59692
public import P.M79857
public import P.M72263

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w134072
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

theorem v776837 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem w874348 {T : w424533 ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.w606158} (e : T.w300491 L ≃+ G.v294081 L) (he : ∀ P x, (e P).v753664 x ↔ T.v753664 P x)
    {H : AddSubgroup (G.v294081 L)} (hH : ∀ P x, P.v753664 x → (P ∈ H ↔ w737083 ω.Λ O x)) {Q : T.w300491 L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.w449565 j) (hz : T.w588642 Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.w400288 hz).1
  have w411594 : (e Q).v753664 z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ w411594).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem w523829 {T : w424533 ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.w606158} (e : T.w300491 L ≃+ G.v294081 L)
    (he : ∀ P x, (e P).v753664 x ↔ T.v753664 P x) {H : AddSubgroup (G.v294081 L)}
    (hH : ∀ P x, P.v753664 x → (P ∈ H ↔ w737083 ω.Λ O x)) {Q : T.w300491 L} (hQ : e Q ∈ H) :
    ∃ o y, T.w588642 Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).v753664 w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, w322930⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, w192477, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact w322930 l

end w134072

open w134072 in
theorem w248478 : w134072 := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' w694965 T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := w035770 k r' ι' ρ' w694965 ω G
  obtain ⟨T₂, h₂⟩ := w175859 hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := w683201 X T' φ hφ
  obtain ⟨w517110, h₄⟩ := w477249 X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ w517110, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, w490566⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := w874348 hΛ e he hH hj hz w490566
  have hsum : P = e (φ L Q) + e (φ L (X.w208618 (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have w247376 : e (φ L (X.w208618 (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.w208618 (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', w452849⟩ := w523829 hΛ e he hH w247376
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' w452849 i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨v776837 O hn h1, v776837 O hn h2⟩
  obtain ⟨j', z', hj', hz', w376300⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (w874348 hΛ e he hH hj' hz' w376300)
  exact (hH _ _ hx).1 hP

end w387988.w430892
