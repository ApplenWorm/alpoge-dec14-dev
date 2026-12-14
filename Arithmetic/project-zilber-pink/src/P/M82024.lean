module

public import P.M02548
public import P.M57481

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ w097175 km σ₁ w840110 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : w988684 l} {w493594 : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev w101306 (h : w307276 𝓜 w493594) (D₀ w097175 z : ℕ) [Fact (2 ≤ z)] (P : w110169) (p : w049791) (km σ₁ w840110 : ℕ)
    {w435135 : Type} [Fintype w435135] (f : (w435135 → w689164 l) → w654877) : w892357 :=
  ⟨w155686 h D₀ w097175, w435135, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, w840110, f⟩

def w982008.v847465 {A : Type} (ε : v188849 T' × v188849 l ≃+ v188849 T) (arg : C → A → v188849 T × (Pl ⊕ U))
    (φ : C → (A → F) → w654877) (t₀ : A) : w982008 C A Pl U → Bool → (Option A → w689164 l) → w654877
  | .inl c, false => fun a => v777704 (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma w982008.w506619 {A : Type} [Fintype A] (ε : v188849 T' × v188849 l ≃+ v188849 T)
    (arg : C → A → v188849 T × (Pl ⊕ U)) (φ : C → (A → F) → w654877) (t₀ : A)
    (a : w982008 C A Pl U × v188849 T' → Option A → w689164 l) :
    ∏ v, ∏ b, w982008.v847465 ε arg φ t₀ v.1 b (a v) =
      v777704 (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, w982008.v847465, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, w781523]
  rw [mul_comm]
  exact congrArg₂ _ (w279204 ⟨fun h c t g => h g (c, t), fun h g w130284 => h w130284.1 w130284.2 g⟩) rfl

lemma w902576 : card (@w574571 w493594) = w493594.a + 3 := by
  simp [w574571, add_comm]

lemma w321501 (h : w307276 𝓜 w493594) (hm : 2 * 2 ^ l ≤ w097175) (ha : w493594.a + 3 ≤ z) {P : w110169} {p : w049791}
    (hV : w493594.v364617 D₀ 0 P.i₀) (ε : v188849 T' × v188849 l ≃+ v188849 T) (arg : C → @w574571 w493594 → v188849 T × (Pl ⊕ U))
    (rel : C → @w107230 w493594) {f : (v188849 T → Pl → F) → w654877}
    (hf : ∀ x, f x = ∑ u : v188849 T → U → F, ∏ g, ∏ c, @w107230.ev w493594 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (w982008 C (@w574571 w493594) Pl U)} {ρ : Equiv.Perm (@w574571 w493594)}
    (s1 : ∀ p, w982008.v958399 arg (σ p) = w982008.v958399 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, w982008.v958399 arg q = w982008.v958399 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (w161820 : (Empty → F) → Prop)
    {f' : (Pl × v188849 T' → w689164 l) → w654877}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    v568754 (w101306 h D₀ w097175 z P p km σ₁ w840110 f') 0 (card (w982008 C (@w574571 w493594) Pl U × v188849 T') * (w493594.a + 6))
      w161820 (fun _ => f')
      fun _ (a : w982008 C (@w574571 w493594) Pl U × v188849 T' → Option (@w574571 w493594) → w689164 l) =>
        v777704 ((∀ p g, a (p, g) none = a (σ p, g + (w982008.v187697 ε arg p - w982008.v187697 ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (w982008.w645499 ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => w982008.v512875 v i,
    fun v b _ => w982008.v847465 ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [v479324.v115716, w902576]; omega, by simp [v479324.v115716]; omega,
    fun _ _ => (v129527.const _).mono (by simp [v479324.v115716]) zero_le',
    fun _ _ => (v129527.const _).mono (by simp [v479324.v115716]) zero_le',
    ?_, ?_, fun _ o => w982008.w258010 o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact w844286.eq h _ _
    · dsimp only [w982008.v847465]
      split_ifs
      · exact w844286.v236714 h hV hm (rel c.1) some _
      · exact w844286.v122109
    all_goals exact w844286.v122109
  · intro κ _
    refine (sum_le_card_nsmul _ _ (w493594.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold o097893
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, w902576]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (w982008.w102530 ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      w982008.v609140 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, w781523, w982008.w506619, ← mul_assoc, w123454, mul_right_comm, w123454]
    exact congrArg (· * _) (w279204 ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma w454986 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (w982008 C A Pl U) ≤ 2 * card A * y := by
  simp only [w982008, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem w027661 (h : w307276 𝓜 w493594) (hm : 2 * 2 ^ l ≤ w097175) (ha : w493594.a + 3 ≤ z) {P : w110169} {p : w049791}
    (hV : w493594.v364617 D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : v188849 T' × v188849 l ≃+ v188849 T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (v188849 T → Pl → F) → w654877} (hf : @w851932 w493594 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((w493594.a + 3) ^ 2 * y * 2 ^ T'))) :
    w418758 (w101306 h D₀ w097175 z P p km σ₁ w840110 fun x : Pl × v188849 T' → w689164 l =>
             f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (w493594.a + 3) (2 * (w493594.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := w188748 (w982008.v958399 (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := v516095 (@w574571 w493594)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (w493594.a + 3) ≃ @w574571 w493594 := (Fintype.equivFinOfCardEq w902576).symm
  have hX : card (w982008 C (@w574571 w493594) Pl U) ≤ 2 * (w493594.a + 3) * y := by
    have := w454986 (A := @w574571 w493594) (by rw [w902576]; omega) hy hP hU hC
    rwa [w902576] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (w982008.w645499 ρ) σ)
    fun p => Equiv.addRight (cond b 0 (w982008.v187697 ε arg p - w982008.v187697 ε arg (σ p)))
  let cell : Bool → Fin z → Option (@w574571 w493594) := fun b j =>
    cond b (if hj : j.1 < w493594.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (w982008 C (@w574571 w493594) Pl U × v188849 T') * (w493594.a + 3) ≤
      2 * ((w493594.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (v188849 T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (w982008 C (@w574571 w493594) Pl U × v188849 T') * ((w493594.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => w724078.2 ⟨_,
      fun p => cond (β k) 0 (w982008.v187697 ε arg p - w982008.v187697 ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@w574571 w493594), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (w493594.a + 3) 1, nofun, _, by simp, v162585.v419109 _, ?_,
      fun _ _ => w300739.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((w321501 h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => w279204 ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [w855738, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [w855738, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [w855738, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [w855738, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (w493594.a + 3) 1 ≤ w493594.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end w357961.v810778.v900361
