module

public import P.M48890

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w333723

@[reducible] def v122109 {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, w229600 := Unit, var := fun _ => i, φ := fun _ => φ }

lemma w655880 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) → w654877}
    (G : Bool → (Fin 4 × w433119 x w → F) → w654877) (h : ∀ c v y, w225675 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    w225675 D (w376492 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → w654877) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, w225675 D (f j) ≤ 2 ^ b) →
      w225675 D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (w645316 _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, w376492, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (w493967 _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => w603083 _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem w175093 [V : Val] {E w227138 Y w865836 w688233 : Type} [Fintype E] [Fintype w865836] [Fintype w227138] [Fintype w688233]
    {S : w911996 (w688233 → F) E w227138 Y} {x w N i D a σ Z s s' : ℕ} {p : w049791} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.v753664 i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.v753664 i φ → S.w131981 V i)
    (Q : w599270 → w227138 → ℕ → Prop) (e : w865836 × Y → w433119 x w) (hw : 0 < w) (hq : card w865836 * card w688233 + N ≤ w)
    (hm : ∀ cd : w865836 → w688233 → F, wt (S.w142773 cd (some false)) + wt (S.w142773 cd (some true)) ≤ x * w)
    (hN : ∀ cd : w865836 → w688233 → F, S.w123946 (Q none) cd → wt (S.w142773 cd none) ≤ N)
    (h1 : card w865836 + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (w865836 × E) + (x + 1) * w ≤ Z) (h4 : card (w865836 × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card w227138 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (w881442 : ∀ X : Fin 4 × w433119 x w → F, (∀ t, w225675 D (S.v333374 i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      w279396 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.v333374 i (Q t) fun b v r => X (v, e (b, r))) : w483981 D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (w865836 × w688233 ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (v122109 i φ).v364617 D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (v122109 i φ).Le V := fun _ => hφ
  have w293067 : S.w131981 (v122109 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have w191004 : ∀ c v, @w516496 (v122109 i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @w550935 (v122109 i φ) _ _ _ _ (w911996.w984348 (V := v122109 i φ) w293067 hw h1 h2 h3 h4 hσ c v) hs
  have w076372 : ∀ b, @w516496 (v122109 i φ) _ s fun X : Fin 4 × w433119 x w → F =>
      S.v333374 i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := v122109 i φ
    refine w550935 (w604805 (w911996.w223075 (ι := Unit ⊕ Fin 4 × w433119 x w) w293067 (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => w843220.v910903 _) 0) (le_trans ?_ hs)
    have a1 : (card w227138 + 1) * Z * 1 ≤ (card w227138 + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card w227138 + 2) h1
    rw [Fintype.card_prod w865836 w688233]
    nlinarith [Nat.zero_le (card w227138 * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have n746359 := fun c v y => @w516496.w847700 (v122109 i φ) _ _ _ _ _ _ (w191004 c v) ok y
  have w043592 := fun b y => @w516496.w847700 (v122109 i φ) _ _ _ _ _ _ (w076372 b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.v333374 i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => w550935 ((w191004 c v).lift' le) hs', fun b => w550935 ((w076372 b).lift' le) hs',
    fun c v y => ⟨@w516496.f670928 (v122109 i φ) _ _ _ _ _ _ (w191004 c v) ok y, (n746359 c v y).trans up⟩, fun b y => (w043592 b y).trans up,
    fun _ _ _ _ _ _ => w911996.w878773, fun _ _ _ => w911996.w689623 hm, fun X => ?_⟩
  have key : w376492 (S.ring i (Q none) q e) (fun b X => S.v333374 i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.v333374 i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [w911996.w875219 hw hm hN X, rfl]
  rw [key]
  refine w881442 X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (w655880 _ n746359 X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (w043592 b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma v818318 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * w553964 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [w553964, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma w654594 {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have w570428 : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have w074350 : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have w850106 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have w392929 := Nat.mul_le_mul_right m w074350
  have w456038 := Nat.div_mul_le_self w (12 * n)
  have w475049 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma w313923 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have w915672 := Nat.mul_le_mul_left C h2
  have w905775 := Nat.mul_le_mul_left C' h2
  have w383179 := Nat.mul_le_mul_right w hC
  have w550517 := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma w684282 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem w238720 {x C C' β n b J K : ℕ} {B : w036615 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, w262327 (w651222 := fun _ => Fin (2 ^ n)) v992182 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (w513829 : card (w053045 J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, w448583 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, w942729, w669737, w980156⟩ := w187355 (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (w053045 J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using w513829)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → w053045 J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.v775217 enc dec).w448773 (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [w911996.v775217]
      split_ifs
      exacts [w980156 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := v818318 x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ w433119 x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨w579066, w850106, κ, w456038, w475049⟩ := w654594 hb hn hm hw hx
  have w247127 : x' * m * n = x' * w := by rw [hm]; ring
  have w187560 : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have w705478 : card (Fin (x' * m) × w870640 n) = 6 * (x' * w) := by simp [← w247127]; ring
  have w231367 : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine w175093 (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * w553964 w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (w079321 κ) e w579066 (by simpa using w456038) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [w705478, add_mul x']; omega)
    (by rw [w705478]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (w684282 hx w579066 (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [w911996.w852636, w911996.w852636, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => w942729 _).trans_eq (by simp [w247127])
  · have h' : w806907 κ none fun c => dec (cd c) := (w081521 ..).1 (by simpa only [w911996.w123946, w911996.v775217, sf] using h)
    rw [w911996.w852636]
    refine (sum_le_sum fun c _ => w669737 (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (w163087 h')).trans_eq (by ring)
  have key : ∀ t, (S.v775217 enc dec).v333374 i (w079321 κ t) (fun c v r => X (v, e (c, r))) = B.v333374 ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => w086941 n fun r => X (v, e (c, r))) t := fun t => by
    rw [w911996.w731220 _ hd]
    simp only [w911996.v333374, w036615.v333374, st, w911996.w123946, sf, w081521]
  simp only [key] at h ⊢
  have w548892 : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, w247127]
    exact Nat.mul_le_mul_left _ w187560
  obtain ⟨c1, c2⟩ := w313923 hC hC' w850106 w475049 w548892
  convert w344239 hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(w086941 n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end w333723
end
end w357961.v810778
