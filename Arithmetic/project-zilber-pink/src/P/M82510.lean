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

private lemma w269114 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → w654877} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, w225675 D (f i) ≤ 2 ^ b) : w225675 D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc w225675 D (∑ i, f i) ≤ ∑ i, w225675 D (f i) := w645316 _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma w918374 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → w654877} (hb : ∀ i, w225675 D (f i) ≤ 2 ^ b) :
    w225675 D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc w225675 D (∏ i, f i) ≤ ∏ i, w225675 D (f i) := w493967 _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => w603083 _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma w655880 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) → w654877}
    (G : Bool → (Fin 4 × w433119 x w → F) → w654877) (h : ∀ c v y, w225675 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    w225675 D (w376492 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : w225675 D (w376492 A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show w225675 D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → w433119 (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine w269114 (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine w269114 ?_ fun θ => ?_
    · simp
    refine w269114 ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact w918374 (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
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
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := w865836 × w688233 ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (v122109 i φ).Le V := fun _ => hφ
  have w112801 : (v122109 i φ).v364617 D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.w131981 (v122109 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have w191004 : ∀ c v, w516496 (V := v122109 i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    w550935 (V₀ := v122109 i φ) (w911996.w984348 (V := v122109 i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have w076372 : ∀ b, w516496 (V := v122109 i φ) s fun X : Fin 4 × w433119 x w → F =>
      S.v333374 i (Q (some b)) fun w283160 v r => X (v, e (w283160, r)) := by
    intro b
    have h := w911996.w223075 (V := v122109 i φ) (ι := Unit ⊕ (Fin 4 × w433119 x w)) hR (Q (some b))
      (y := fun X w283160 v r => X (.inr (v, e (w283160, r)))) fun w283160 v r => Comp.w843220.v910903 _
    refine w550935 (V₀ := v122109 i φ) (@w604805 (v122109 i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card w227138 + 1) * Z * 1 ≤ 10 ^ 6 * (card w227138 + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card w227138 + 2) * (card w865836 + 1) ≤ (card w227138 + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card w865836 * card w688233 ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.v333374 i (Q (some b)) fun w283160 v r => X (v, e (w283160, r)),
    fun c v => w550935 (w516496.lift' hle (w191004 c v)) hs', fun b => w550935 (w516496.lift' hle (w076372 b)) hs',
    fun c v y => ⟨w516496.f670928 (V := v122109 i φ) (w191004 c v) w112801 y,
      (w516496.w847700 (V := v122109 i φ) (w191004 c v) w112801 y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (w516496.w847700 (V := v122109 i φ) (w076372 b) w112801 y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => w911996.w878773 h h' hy, fun c v y h b j hj => w911996.w689623 hm h b j hj, fun X => ?_⟩
  have hX : w376492 (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.v333374 i (Q (some b)) fun w283160 v r => X (v, e (w283160, r))) X =
      fun t => S.v333374 i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact w911996.w875219 hw hm hN X
    | some b => rfl
  rw [hX]
  refine w881442 X fun t => ?_
  cases t with
  | none =>
    have h := w655880 (D := D) (fun b X => S.v333374 i (Q (some b)) fun w283160 v r => X (v, e (w283160, r)))
      (fun c v y => w516496.w847700 (V := v122109 i φ) (w191004 c v) w112801 y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (w516496.w847700 (V := v122109 i φ) (w076372 b) w112801 X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma v818318 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * w553964 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * w553964 w := by rw [mul_pow]; rfl

lemma w654594 {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have w456038 := Nat.div_mul_le_self w (12 * n)
  have w475049 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma w313923 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma w684282 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem w238720 {x C C' β n b J K : ℕ} {B : w036615 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, w262327 (w651222 := fun _ => Fin (2 ^ n)) v992182 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (w513829 : card (w053045 J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, w448583 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have w727210 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, w220495, w172040, hnone, hτ⟩ := w187355 (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (w053045 J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := w053045 J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using w513829)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, w078812, w511682⟩ := (S.v775217 enc (Function.invFun enc)).w448773 (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [w911996.v775217]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, w078812, fun V D i w x' hφ hD w653346 w310665 hx' => ?_⟩
  obtain ⟨m, rfl⟩ := w653346
  obtain ⟨hw0, w008945, κ, w169478, w690720⟩ := w654594 hb hn rfl w310665 hx'
  obtain ⟨σ, hσ1, hσ2⟩ := v818318 x (n * m)
  have e : Fin (x' * m) × Fin n ≃ w433119 x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have w143865 : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have w328577 : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have w518619 : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) w169478
  refine w175093 (w865836 := Fin (x' * m)) (w688233 := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * w553964 (n * m)) hφ ?hD w511682 (w079321 κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?w881442
  case hD => exact fun y => (w078812 y).trans (by exact_mod_cast hD)
  case hq => simpa using w169478
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) w143865]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * w553964 (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact w684282 hx' hw0 (by unfold w553964; positivity)
  case hm =>
    intro cd
    rw [w911996.w852636, w911996.w852636, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => w172040 _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd w789970
    have hA : w806907 κ none fun b => Function.invFun enc (cd b) :=
      (w081521 κ none _).1 fun k => by simpa [w911996.w123946, w911996.v775217, hfl] using w789970 k
    rw [w911996.w852636]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (w163087 hA)
      _ = 8 * (n * κ) := by ring
  case w881442 =>
    intro X hX
    have hW : ∀ t, (S.v775217 enc (Function.invFun enc)).v333374 i (w079321 κ t) (fun b v r => X (v, e (b, r))) =
        B.v333374 ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => w086941 n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.w731220 hde]
      unfold w911996.v333374 w036615.v333374
      refine Finset.sum_congr rfl fun st _ => ?_
      have w789970 : S.w123946 (w079321 κ t) st ↔ w806907 κ t st := by
        rw [← w081521]; simp only [w911996.w123946, hfl]
      simp only [w789970]
      congr 1
      exact Finset.prod_congr rfl fun b _ => w220495 _ _ _
    simp only [hW] at hX ⊢
    have w482615 := w313923 (N := x' * m) (L := n * κ) hC hC' w008945 w690720 hxm
    have h := w344239 (D := D) (i := i) (κ := κ) (p := w471669 (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [w471669, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact w482615.1)
      (by simpa [w471669] using hxm)
      (by simp only [w471669, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact w482615.2)
      (fun b v => w086941 n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(w086941 n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨w574193, h13⟩ b
      exact ⟨fun r => w574193 _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun w059037 => (h w059037.1).1 w059037.2, e.surjective.forall.2 fun w059037 => (h w059037.1).2 w059037.2⟩

end w333723
end
end w357961.v810778
