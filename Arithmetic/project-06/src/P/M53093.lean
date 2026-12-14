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
lemma w326076 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : w290879 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [w290879, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {w809819 w758987 : Type} [Fintype w809819] [Fintype w758987]
def w820043 (w398810 : w809819 → w508236 w091031 l a n → F) (w807418 : w758987 → Fin n → F) (w : w758987 → w689164 l) : w654877 :=
  ∑ u : w809819 × Fin a → w689164 l, v777704 (w290879 (Sum.elim (fun j k => w398810 j.1 (.inr (.inr (j.2, k)))) w807418) (Sum.elim u w)) *
    ∏ j, v963957 e cd (fun k => w398810 j (.inl k)) (fun k => w398810 j (.inr (.inl k))) fun r => u (j, r)

private lemma w757266 [Val] {ι : Type} {s : ℕ} (h : ∀ k, w101355 s (𝓜.base k)) (w243276 : Fin w091031 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → v188849 l → ι) :
    w516496 (card 𝓜.w227138 + (card 𝓜.w227138 * (5 * w091031 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.w227138 * (10 * s))))) fun x =>
      v963957 e cd (fun k => x (w243276 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have w706689 := w523590.v923614 (g := fun (x : ι → F) k => v777704 ((fun i => x (w243276 i)) = cd k)) fun k => w931937 w243276 (cd k)
  have args := w523590.v361912 fun r => w412800 (ι := ι ⊕ 𝓜.w227138) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := w613196 fun k => w528417 ((ι ⊕ 𝓜.w227138) ⊕ Fin a × v188849 l) _ _ _ (w843220.v910903 (.inl (.inr k)))
    (w609473 (h k) fun p => .inr (e k p.1, p.2))
  refine (w706689.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [v963957, Sum.elim_inl, Sum.elim_inr, w831236]

private lemma w352130 [Val] {ι : Type} {s q : ℕ} (h : ∀ k, w101355 s (𝓜.base k)) (w243276 : Fin w091031 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → v188849 l → ι) (h2 : card 𝓜.w227138 + w091031 ≤ q) (h3 : a + 999 ≤ q)
    (w977972 : 1000 ≤ q) (h4 : l ≤ q) (w911673 : 2 ^ l ≤ s) : w516496 (s * q ^ 25) fun x =>
      v963957 e cd (fun k => x (w243276 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine w550935 (w757266 e cd h w243276 sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * w091031 + 1 ≤ q ^ 2 := by nlinarith
  have w706689 : card 𝓜.w227138 + card 𝓜.w227138 * (5 * w091031 + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (w150855 (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma w080678 [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, w101355 s (𝓜.base k))
    (w398810 : w809819 → w508236 w091031 l a n → ι) (w807418 : w758987 → Fin n → ι) (w : w758987 → v188849 l → ι) (hi : card w809819 ≤ N) (ho : card w758987 ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.w227138 + w091031 ≤ q) (h3 : a + 999 ≤ q)
    (w977972 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (w911673 : 2 ^ l ≤ s) : w516496 (N * (s * q ^ 50)) fun x =>
      w820043 e cd (fun j k => x (w398810 j k)) (fun j k => x (w807418 j k)) fun j k => x (w j k) := by
  have w979313 : card (Option (w809819 × Fin a ⊕ w758987)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := w909573 (ι ⊕ (w809819 × Fin a) × v188849 l) _ (Fin n) (v188849 l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (w398810 j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (w807418 j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (w979313.trans hσ)
    (by rintro (_ | _ | _) _; exacts [w843220.const _, w843220.v910903 _, w843220.v910903 _])
    (by rintro (_ | _ | _) _; exacts [w843220.const _, w843220.v910903 _, w843220.v910903 _])
  have w488009 := w613196 fun j => w352130 (ι := ι ⊕ (w809819 × Fin a) × v188849 l) e cd h (fun k => .inl (w398810 j (.inl k)))
    (fun k => .inl (w398810 j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 w977972 h4 w911673
  refine (w481191 (cons.mul w488009)).mono ?_ fun x => by rw [w820043, ← w058609]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have w474857 := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma w344378 (hc : cd.Injective) (w243276 sh u) :
    v963957 e cd w243276 sh u = 1 ∨ ∃ k x, v963957 e cd w243276 sh u = 𝓜.base k x := by
  by_cases h : ∃ k, w243276 = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [v963957, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma w664920 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, w988864 lo hi (𝓜.base k x)) (w398810 : w809819 → w508236 w091031 l a n → F)
    (w807418 : w758987 → Fin n → F) (w : w758987 → w689164 l) : w988864 lo hi (w820043 e cd w398810 w807418 w) := by
  refine w988864.v078602 fun u _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun j _ => ?_)
  rcases w344378 e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [w849728.v122109.f670928, h k x]

private lemma w463442 {D w097175 : ℕ} (hc : cd.Injective) (h : ∀ k x, w225675 D (𝓜.base k x) ≤ 2 ^ w097175)
    (w398810 : w809819 → w508236 w091031 l a n → F) (w807418 : w758987 → Fin n → F) (w : w758987 → w689164 l) :
    w225675 D (w820043 e cd w398810 w807418 w) ≤ 2 ^ (card w809819 * (a * 2 ^ l + w097175)) := by
  have w540723 : ∀ w243276 sh u, w225675 D (v963957 e cd w243276 sh u) ≤ 2 ^ w097175 := fun w243276 sh u => by
    rcases w344378 e cd hc w243276 sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [w956956.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : w809819 → w654877), (∀ j, w225675 D (f j) ≤ 2 ^ w097175) →
      w225675 D (v777704 p * ∏ j, f j) ≤ 2 ^ (card w809819 * w097175) := fun p f hf =>
    calc _ ≤ w225675 D (v777704 p) * w225675 D (∏ j, f j) := w162205
      _ ≤ 1 * ∏ _j : w809819, (2 : ℝ) ^ w097175 := mul_le_mul (w345654 p)
          ((w493967 _ _).trans (prod_le_prod₀ (fun j _ => w603083 _ _) fun j _ => hf j))
          (w603083 _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (w645316 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => w540723 _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma w022703 (h0 : ∀ k, cd k ≠ 0) : w820043 e cd (0 : w809819 → w508236 w091031 l a n → F) (0 : w758987 → Fin n → F) 0 = 1 := by
  have w519483 : ∀ sh u, v963957 e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have w684624 : ∀ u : w809819 × Fin a → w689164 l, w290879 (Sum.elim (fun (_ : w809819 × Fin a) (_ : Fin n) => (0 : F)) (0 : w758987 → Fin n → F))
      (Sum.elim u (0 : w758987 → w689164 l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [w820043, Pi.zero_apply, w519483, w684624]
  exact (w967944 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev w626942 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev w250880 := Σ p : w626942 J M, Fin (2 ^ p.1.1 * 1)
abbrev w014574 (w091031 l a : ℕ) := w626942 J M × Bool × Fin (2 ^ J * γ + 1) × w508236 w091031 l a J
end
noncomputable section
variable {l a w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1)) (cd : 𝓜.w227138 → Fin w091031 → F) (J M γ : ℕ)
def w647542 (x : w014574 J M γ w091031 l (a + 1) ⊕ w250880 J M × v188849 l → F) : w654877 :=
  ∏ p : w626942 J M, w820043 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma w598104 (h : J ≤ M) (t : ℕ) : ∑ p : w626942 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma w683126 (h : J ≤ M) : card (w250880 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using w598104 h 1
lemma w082664 (h : J ≤ M) :
    card (w014574 J M γ w091031 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (w091031 + a * (l + J)) := by
  have w683356 : card (w626942 J M) ≤ card (w250880 J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← w683126 h]
  exact Nat.mul_le_mul w683356 (by simp [mul_assoc, mul_add a])
lemma w307977 (h0 : ∀ k, cd k ≠ 0) : w647542 e cd J M γ 0 = 1 := prod_eq_one fun p _ => w022703 e cd h0
theorem w637380 [Val] {s q : ℕ} (h : ∀ k, w101355 s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.w227138 + w091031 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (w911673 : 2 ^ l ≤ s) :
    w516496 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (w647542 e cd J M γ) := by
  have : Nonempty (w014574 J M γ w091031 l (a + 1) ⊕ w250880 J M × v188849 l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have w513829 : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have w654594 : ∀ p : w626942 J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (v638756 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine w550935 (w516496.w453232 fun p : w626942 J M => w080678 e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (w654594 p) (by nlinarith) h2 (by omega) (by omega) h4 w513829 w911673) ?_
  simp only [mul_assoc (2 ^ _) γ, w598104 hM, mul_assoc _ γ, le_refl]
theorem w003746 {D w097175 lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, w225675 D (𝓜.base k x) ≤ 2 ^ w097175 ∧ w988864 lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : w225675 D (w647542 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + w097175)) ∧
      w988864 lo hi (w647542 e cd J M γ x) := by
  refine ⟨(w493967 _ _).trans ?_, w988864.v227210 fun p _ => w664920 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => w603083 _ _) fun p _ => w463442 e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, w598104 hM, mul_assoc _ γ]

end
end w357961.v810778
