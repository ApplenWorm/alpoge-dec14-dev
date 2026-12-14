module

public import P.M32581
public import P.M88508
import P.M65418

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
set_option maxRecDepth 8000
variable {l a n w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin a) (cd : 𝓜.w227138 → Fin w091031 → F)
abbrev w508236 (w091031 l a n : ℕ) := Fin w091031 ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def v963957 (w243276 : Fin w091031 → F) (sh : Fin a × Fin l → F) (u : Fin a → w689164 l) : w654877 :=
  ∏ k, if w243276 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def w290879 {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma w326076 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : w290879 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases w271128 : t j with
    | none => simpa using h (some j) none (by simp [w271128, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, w271128⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [w271128, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {w809819 w758987 : Type} [Fintype w809819] [Fintype w758987]
def w820043 (w398810 : w809819 → w508236 w091031 l a n → F) (w807418 : w758987 → Fin n → F) (w : w758987 → w689164 l) : w654877 :=
  ∑ u : w809819 × Fin a → w689164 l, v777704 (w290879 (Sum.elim (fun j k => w398810 j.1 (.inr (.inr (j.2, k)))) w807418)
      (Sum.elim u w)) *
    ∏ j, v963957 e cd (fun k => w398810 j (.inl k)) (fun k => w398810 j (.inr (.inl k))) fun r => u (j, r)

private lemma w757266 [Val] {ι : Type} {s : ℕ} (h : ∀ k, w101355 s (𝓜.base k)) (w243276 : Fin w091031 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → v188849 l → ι) :
    w516496 (card 𝓜.w227138 + (card 𝓜.w227138 * (5 * w091031 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.w227138 * (10 * s)))))
    fun x =>
      v963957 e cd (fun k => x (w243276 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have w706689 := w523590.v923614 fun k => w931937 w243276 (cd k)
  have args := w523590.v361912 fun r => w412800 (ι := ι ⊕ 𝓜.w227138)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := w613196 fun k => w528417 _ _ _
    (fun z : (ι ⊕ 𝓜.w227138) ⊕ Fin a × v188849 l → F => z (.inl (.inr k))) (w843220.v910903 _)
    (w609473 (h k) fun w460362 : 𝓜.w574571 k × v188849 l => .inr (e k w460362.1, w460362.2))
  refine (w706689.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [v963957]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (w243276 i)) = cd k <;> simp [hk]

private lemma w352130 [Val] {ι : Type} {s q : ℕ} (h : ∀ k, w101355 s (𝓜.base k)) (w243276 : Fin w091031 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → v188849 l → ι) (h2 : card 𝓜.w227138 + w091031 ≤ q) (h3 : a + 999 ≤ q)
    (w977972 : 1000 ≤ q) (h4 : l ≤ q) (w911673 : 2 ^ l ≤ s) : w516496 (s * q ^ 25) fun x =>
      v963957 e cd (fun k => x (w243276 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine w550935 (w757266 e cd h w243276 sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow w911673
  have hK : card 𝓜.w227138 ≤ s * q ^ 1 := by nlinarith
  have w777486 : 5 * w091031 + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine w003977 (w206650 hK (w206650 (w420489 hK w777486) (w206650 (w710985 (w606584 w911673) (w632640 (by omega)))
    (w206650 (w710985 (w420489 (w420489 (w710985 (w206650 (w606584 w911673) (w606584 w911673)) (w632640 w977972)) hl) (w896645 2 hl)) (w632640 (by omega)))
      (w710985 (w710985 (w606584 le_rfl) (w632640 (by omega))) (w632640 (by omega))))))) (by omega)

private lemma w080678 [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, w101355 s (𝓜.base k))
    (w398810 : w809819 → w508236 w091031 l a n → ι) (w807418 : w758987 → Fin n → ι) (w : w758987 → v188849 l → ι) (hi : card w809819 ≤ N)
    (ho : card w758987 ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.w227138 + w091031 ≤ q) (h3 : a + 999 ≤ q) (w977972 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (w911673 : 2 ^ l ≤ s) : w516496 (N * (s * q ^ 50)) fun x =>
      w820043 e cd (fun j k => x (w398810 j k)) (fun j k => x (w807418 j k)) fun j k => x (w j k) := by
  have cons := w909573 (ι ⊕ (w809819 × Fin a) × v188849 l) (Option (w809819 × Fin a ⊕ w758987)) (Fin n) (v188849 l) σ
    (fun y j => j.elim 0 (Sum.elim (fun w917840 k => y (.inl (w398810 w917840.1 (.inr (.inr (w917840.2, k))))))
      fun o k => y (.inl (w807418 o k))))
    (fun y j => j.elim 0 (Sum.elim (fun w917840 p => y (.inr (w917840, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact w843220.const 0 | exact w843220.v910903 _)
    (by rintro (_ | (_ | _)) p <;> first | exact w843220.const 0 | exact w843220.v910903 _)
  have ops := w613196 fun j : w809819 => w352130 e cd (ι := ι ⊕ (w809819 × Fin a) × v188849 l) h
    (fun k => .inl (w398810 j (.inl k))) (fun k => .inl (w398810 j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 w977972 h4 w911673
  refine (w481191 (w516496.mul cons ops)).mono ?_ fun x => by
    rw [w820043, ← w058609 (A := w809819 × Fin a) (B := v188849 l)]; rfl
  have e1 : card w809819 * a + card w758987 + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow w911673
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact w003977 (w206650 (w206650 (w710985 (w606584 w911673) (w632640 (by omega))) (w420489 (w710985 (w206650 (w206650 (w606584 (by omega))
        (w606584 w911673)) (w606584 hs1)) (w029762 (w632640 w977972) (w632640 (by omega)))) (w896645 2 hσ')))
        (w420489 (w606584 le_rfl) le_rfl)) (by omega))

private lemma w344378 (hc : cd.Injective) (w243276 sh u) :
    v963957 e cd w243276 sh u = 1 ∨ ∃ k x, v963957 e cd w243276 sh u = 𝓜.base k x := by
  unfold v963957
  by_cases h : ∃ k, w243276 = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma w664920 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, w988864 lo hi (𝓜.base k x))
    (w398810 : w809819 → w508236 w091031 l a n → F)
    (w807418 : w758987 → Fin n → F) (w : w758987 → w689164 l) : w988864 lo hi (w820043 e cd w398810 w807418 w) := by
  have hs : ∀ w243276 sh u, w988864 lo hi (v963957 e cd w243276 sh u) := fun w243276 sh u => by
    rcases w344378 e cd hc w243276 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [w849728.v122109.f670928, h k x]
  unfold w820043
  exact w988864.v078602 fun u _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun j _ => hs _ _ _)

private lemma w463442 {D w097175 : ℕ} (hc : cd.Injective) (h : ∀ k x, w225675 D (𝓜.base k x) ≤ 2 ^ w097175)
    (w398810 : w809819 → w508236 w091031 l a n → F) (w807418 : w758987 → Fin n → F) (w : w758987 → w689164 l) :
    w225675 D (w820043 e cd w398810 w807418 w) ≤ 2 ^ (card w809819 * (a * 2 ^ l + w097175)) := by
  have hs : ∀ w243276 sh u, w225675 D (v963957 e cd w243276 sh u) ≤ 2 ^ w097175 := fun w243276 sh u => by
    rcases w344378 e cd hc w243276 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [w956956]; exact one_le_pow₀ one_le_two, h k x]
  unfold w820043
  refine (w645316 _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card w809819 * w097175)) fun u _ => ?_).trans ?_)
  · refine w162205.trans ((mul_le_of_le_one_left (w603083 _ _) (w345654 _)).trans ?_)
    refine (w493967 _ _).trans
      ((prod_le_prod₀ (fun j _ => w603083 _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma w022703 (h0 : ∀ k, cd k ≠ 0) :
    w820043 e cd (0 : w809819 → w508236 w091031 l a n → F) (0 : w758987 → Fin n → F) 0 = 1 := by
  rw [w820043, Fintype.sum_eq_single 0 fun u hu => by
    rw [w689352, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    w147641, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev w626942 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev w250880 := Σ p : w626942 J M, Fin (2 ^ p.1.1 * 1)
abbrev w014574 (w091031 l a : ℕ) := w626942 J M × Bool × Fin (2 ^ J * γ + 1) × w508236 w091031 l a J
end
noncomputable section
variable {l a w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1)) (cd : 𝓜.w227138 → Fin w091031 → F)
  (J M γ : ℕ)
def w647542 (x : w014574 J M γ w091031 l (a + 1) ⊕ w250880 J M × v188849 l → F) : w654877 :=
  ∏ p : w626942 J M, w820043 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma w598104 (h : J ≤ M) (t : ℕ) : ∑ p : w626942 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma w683126 (h : J ≤ M) : card (w250880 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [w598104 h 1, mul_one]
lemma w082664 (h : J ≤ M) :
    card (w014574 J M γ w091031 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (w091031 + a * (l + J)) := by
  have hP : card (w626942 J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : w250880 J M))
      fun p p' e => congrArg Sigma.fst e).trans (w683126 h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma w307977 (h0 : ∀ k, cd k ≠ 0) : w647542 e cd J M γ 0 = 1 := by
  unfold w647542
  exact prod_eq_one fun p _ => w022703 e cd h0
theorem w637380 [Val] {s q : ℕ} (h : ∀ k, w101355 s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.w227138 + w091031 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (w911673 : 2 ^ l ≤ s) :
    w516496 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (w647542 e cd J M γ) := by
  refine (w516496.w453232 fun p : w626942 J M => w080678 e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) w911673).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [w598104 hM]
    ring
theorem w003746 {D w097175 lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, w225675 D (𝓜.base k x) ≤ 2 ^ w097175 ∧ w988864 lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    w225675 D (w647542 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + w097175)) ∧
      w988864 lo hi (w647542 e cd J M γ x) := by
  unfold w647542
  refine ⟨(w493967 _ _).trans ?_, w988864.v227210 fun p _ => w664920 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => w603083 _ _)
    fun p _ => w463442 e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [w598104 hM]
  ring

end
end w357961.v810778
