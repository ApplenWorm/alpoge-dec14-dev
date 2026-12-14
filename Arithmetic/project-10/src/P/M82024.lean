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

variable {l T T' z D₀ w097175 km σ₁ w840110 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : w988684 l} {w493594 : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev w101306 (h : w307276 𝓜 w493594) (D₀ w097175 z : ℕ) [Fact (2 ≤ z)] (P : w110169) (p : w049791) (km σ₁ w840110 : ℕ) {w435135 : Type}
    [Fintype w435135] (f : (w435135 → w689164 l) → w654877) : w892357 :=
  ⟨w155686 h D₀ w097175, w435135, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, w840110, f⟩

def w982008.v847465 {A : Type} (ε : v188849 T' × v188849 l ≃+ v188849 T) (arg : C → A → v188849 T × (Pl ⊕ U)) (φ : C → (A → F) → w654877)
    (t₀ : A) : w982008 C A Pl U → Bool → (Option A → w689164 l) → w654877
  | .inl c, false => fun a => v777704 (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma w982008.w506619 {A : Type} [Fintype A] (ε : v188849 T' × v188849 l ≃+ v188849 T) (arg : C → A → v188849 T × (Pl ⊕ U))
    (φ : C → (A → F) → w654877) (t₀ : A) (a : w982008 C A Pl U × v188849 T' → Option A → w689164 l) :
    ∏ v, ∏ b, w982008.v847465 ε arg φ t₀ v.1 b (a v) = v777704 (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, w982008.v847465, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, w781523]
  rw [mul_comm]
  exact congrArg (· * _) (w279204 ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma w902576 : card (@w574571 w493594) = w493594.a + 3 := by simp [add_comm]

lemma w321501 (h : w307276 𝓜 w493594) (hm : 2 * 2 ^ l ≤ w097175) (ha : w493594.a + 3 ≤ z) {P : w110169} {p : w049791}
    (hV : w493594.v364617 D₀ 0 P.i₀) (ε : v188849 T' × v188849 l ≃+ v188849 T) (arg : C → @w574571 w493594 → v188849 T × (Pl ⊕ U))
    (rel : C → @w107230 w493594) {f : (v188849 T → Pl → F) → w654877}
    (hf : ∀ x, f x = ∑ u : v188849 T → U → F, ∏ g, ∏ c, @w107230.ev w493594 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (w982008 C (@w574571 w493594) Pl U)} {ρ : Equiv.Perm (@w574571 w493594)} (s1 : ∀ p, w982008.v958399 arg (σ p) = w982008.v958399 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, w982008.v958399 arg q = w982008.v958399 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (w161820 : (Empty → F) → Prop)
    {f' : (Pl × v188849 T' → w689164 l) → w654877} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    v568754 (w101306 h D₀ w097175 z P p km σ₁ w840110 f') 0 (card (w982008 C (@w574571 w493594) Pl U × v188849 T') * (w493594.a + 6)) w161820 (fun _ => f')
      fun _ (a : w982008 C (@w574571 w493594) Pl U × v188849 T' → Option (@w574571 w493594) → w689164 l) =>
        v777704 ((∀ p g, a (p, g) none = a (σ p, g + (w982008.v187697 ε arg p - w982008.v187697 ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (w982008.w645499 ρ p, g) (some r)) := by
  have w020316 := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => w982008.v512875 v i, fun v b _ => w982008.v847465 ε arg (fun c => @w107230.ev w493594 (rel c))
    (.inl 0) v.1 b, by simp [v479324.v115716]; omega, by simp [v479324.v115716]; omega,
    fun _ _ => (v129527.const _).mono (by simp [v479324.v115716]) zero_le, fun _ _ => (v129527.const _).mono (by simp [v479324.v115716]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => w982008.w258010 o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact w844286.eq h ..
    · simp only [w982008.v847465]
      split_ifs
      exacts [w844286.v236714 h hV hm (rel c.1) some _, w844286.v122109]
    all_goals exact w844286.v122109
  · refine (sum_le_card_nsmul _ _ (card (Option (@w574571 w493594)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, w902576, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← w982008.w102530 ε arg x (fun c => @w107230.ev w493594 (rel c)) (.inl 0)]
    refine (w982008.v609140 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @w107230.ev w493594 (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, w781523, w982008.w506619, ← mul_assoc, mul_right_comm, w123454, w123454]
    exact congrArg (· * _) (w279204 ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma w454986 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (w982008 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem w027661 (h : w307276 𝓜 w493594) (hm : 2 * 2 ^ l ≤ w097175) (ha : w493594.a + 3 ≤ z) {P : w110169} {p : w049791}
    (hV : w493594.v364617 D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : v188849 T' × v188849 l ≃+ v188849 T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (v188849 T → Pl → F) → w654877} (hf : @w851932 w493594 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((w493594.a + 3) ^ 2 * y * 2 ^ T'))) :
    w418758 (w101306 h D₀ w097175 z P p km σ₁ w840110 fun x : Pl × v188849 T' → w689164 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (w493594.a + 3) (2 * (w493594.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := w188748 (w982008.v958399 arg)
  obtain ⟨ρ, r2⟩ := v516095 (@w574571 w493594)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = w493594.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @w574571 w493594 := (Fintype.equivFinOfCardEq (w902576.trans hα.symm)).symm
  have hY : card (w982008 C (@w574571 w493594) Pl U) ≤ 2 * α * y := by
    simpa only [w902576, hα] using w454986 (A := @w574571 w493594) (w902576 ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (w982008 C (@w574571 w493594) Pl U × v188849 T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := w321501 (km := km) (σ₁ := σ₁) (w840110 := w840110) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (w767388 σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (w982008 C (@w574571 w493594) Pl U × v188849 T') = w974855 at hX hS
  have hB' : card D * (w974855 * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have w503436 : 4 * (w974855 * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (w982008 C (@w574571 w493594) Pl U × v188849 T') := fun b => Equiv.prodShear (cond b (w982008.w645499 ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (w982008.v187697 ε arg p - w982008.v187697 ε arg (σ p)))
  let cell : Bool → Fin z → Option (@w574571 w493594) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (w974855 * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    w724078.2 ⟨_, fun p => cond (β k) 0 (w982008.v187697 ε arg p - w982008.v187697 ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@w574571 w493594), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, v162585.v419109 _, (hS.mono le_rfl ?_).congr fun ω a => w279204 ?_, fun _ _ => w300739.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (w974855 * w493594.a)]
  · nlinarith [Nat.zero_le (w974855 * w493594.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (w974855 * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end w357961.v810778.v900361
