import P.M21264
import P.M22185
import P.M10249
import P.M88026

set_option autoImplicit false
noncomputable section
namespace w299695.X
open w810138 MvPolynomial w434710
variable {g M : ℕ}

theorem w735080 {ι : Type} {δ : ℕ} (Z : ι → Set (w300491 g)) (h : ∀ i, w350593 Set.univ M δ (Z i)) (s : Finset ι) :
    w350593 Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', w747348, w583709⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, w583709]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, w066881⟩ := (a1 P hP).1
      obtain ⟨n, n1, w570428⟩ := (w747348 Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, w066881.mul w570428⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem w059564 (f : w409063) {𝒯} (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} (hΓ : ∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : w524132 R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (w300491 g)} (hW : w989219 (w382262 Γ) W)
    (hd : w239815 Set.univ M (dim (w382262 Γ) W) ω W) : w350593 Set.univ M (w731930 12 R) W := by
  classical
  have hno := (f.w602140 _ _ _ _ _ (f.w505413 g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, w005232, hinv, -, -⟩ := f.w524808 g M 𝒯 hl
  have ia : w035694.w703726 (fun (γ : w467740 g) τ => v089970 γ.1 τ) Γ (w499241 g) := fun τ hτ =>
    ⟨w115685 f.w586532 τ, fun γ _ => ⟨w893910 f.w586532 γ hτ, fun δ _ => w108821 f.w586532 δ γ hτ⟩⟩
  have w590779 : w035694.w104775 (fun (γ : w467740 g) τ => v089970 γ.1 τ) Γ (w499241 g) (F.w357546 (w814753 M)) := fun W hW =>
    ⟨w454153 f.w586532 hidx hinv Γ hW, fun γ _ => w005232 γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := w035694.w338638 (f.w742888 g M 𝒯 hl Γ hΓ) f.w398042 hno ia w590779 hW
  have hs := w035694.w253824 hY.1
  have e : dim (w382262 Γ) _ = U.w293545 M Y := w035694.w152397 (f.w742888 g M 𝒯 hl Γ hΓ) f.w398042 hno ia w590779 hY
  rw [e] at hd
  have c := U.w602770.w857667 f.w294458 f.w227671 f.w602140 f.w505413 hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, w042049, w182631⟩ := hd c
    exact ⟨n, P, p1, p2, w042049, fun τ h => w182631 τ (w035694.w997941 ia hs h)⟩
  have := Fintype.ofFinite (w467740 g ⧸ w006465 g M)
  have st : ∀ s ∈ w006465 g M, ∀ τ ∈ Y, v089970 s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := w735080 (fun q : w467740 g ⧸ w006465 g M => v089970 q.out.1 '' Y) (fun q => w799528 f.w524808 f.w586532 hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.v558824 ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (w299399 f.w524808 f.w586532 hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.v570375 hM) (Le.mul (j := 7) .v952775 (Le.pow (j := 5) (.v570375 hM') .v952775)))
      (.v570375 hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← w108821 f.w586532 _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, w108821 f.w586532 _ _ (hs h')]⟩

theorem w505643 (f : w409063) (hg : w101002) (h : w374723) : w166273 :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  w059564 f (hg g M h0 h1).w441847 hΓ (ω := w131897 g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, w042049, w182631⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨w042049.1, fun _ => trivial⟩, w182631⟩

end w299695.X
