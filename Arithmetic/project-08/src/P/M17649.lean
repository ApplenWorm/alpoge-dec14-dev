module

public import P.M14232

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

lemma w856803 (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : w654877) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma w175930 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : w654877) := by
  rw [w856803, mono, Finsupp.single_zero]; exact mul_one _
lemma w701050 (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma w556401 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = v777704 p * mono i a := by
  by_cases h : p <;> simp [h, w701050]

def w331486 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, w843220 (g · k)) → w516496 1 fun x => mono i (ψ (g x))

structure w228079 where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] w228079.fin

lemma w333696 {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → w228079) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.v753664 i φ → ∀ m, w331486 V i (T m).ψ := by
  obtain ⟨w996693⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (w996693 m) = m := ⟨_, Function.leftInverse_invFun w996693.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine w987486 (w516496.w939384 hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (w996693 m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact w843220.v740925 (fun _ => hg _) fun _ => w843220.const _
    · exact w843220.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (w996693 m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def v076777 {w688233 E : Type} (f : (w688233 → F) → E → F) (y : w688233 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma w346093 {w688233 E : Type} (f : (w688233 → F) → E → F) (y : w688233 ⊕ E → F) : (v076777 f y).2 = 0 := by
  unfold v076777; split_ifs <;> rfl
lemma w860099 {w688233 E : Type} (i : ℕ) (f : (w688233 → F) → E → F) (c : w688233 → F) (a : E → F) :
    mono i (v076777 f (Sum.elim c a)) = v777704 (a = f c) :=
  (w556401 ..).trans (by rw [w175930]; exact mul_one _)

variable [V : Val] {ι w688233 E w865836 J : Type} {s i : ℕ}

lemma w678261 [Nonempty ι] [Fintype w865836] [Fintype E] {f : (w688233 → F) → E → F} (hf : w331486 V i (v076777 f))
    {cd : (ι → F) → w865836 → w688233 → F} (hc : ∀ b k, w843220 (cd · b k)) {Φ : (ι ⊕ w865836 × E → F) → w654877} (h : w516496 s Φ) :
    w516496 (card (w865836 × E) + (card w865836 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := w613196 fun b : w865836 => hf (ι ⊕ w865836 × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).w876644 Sum.inl, w843220.v910903 _])
  refine w987486 (w550935 (w481191 (h1.mul h)) (by simp)) fun x => ?_
  simp only [w860099, Sum.elim_inl, Sum.elim_inr, w781523]
  rw [← w967944 (fun p : w865836 × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma w000793 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) (Q : ℕ → Prop) :
    w516496 (4000 * (card J + 1)) fun x => v777704 (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine w550935 (w243959 (w782360 (w846913 (w := l + 1) (fun j => (ha j).w876644 Sum.inl) fun k => w843220.v910903 (.inr k))
    (w638728 (fun k => w843220.v910903 (.inr k)) fun o => v777704 (Q (w733006 o)))) (fun x => w687516 (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨w348184 h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : w733006 (w687516 (l + 1) (wt (a x))) = wt (a x) := w042790 ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma w966565 [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, w843220 (act · j)) (w573381 : ∀ j, w843220 (val · j))
    (ho : ∀ j, w843220 (out · j)) : w516496 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      v777704 (∀ o, out x o = v844889 (act x · = 1) (val x) (ε o)) := by
  refine w987486 (w550935 (w709088 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => w573381 j) fun j _ => ho _) ?_) fun x => w279204 ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, w268846, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma w438174 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : v844889 (a · = 1) v n = 0 :=
  @w944709 Val.v509967 _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma w434752 [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, v844889 (a · = 1) v (ε o) = v844889 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@w567012 Val.v509967 _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨v857391 (a · = 1) j, (@w860225 Val.v509967 _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @w329456 Val.v509967 _ _ _ _ (a · = 1) _ _ hj] using this

end w333723
end
end w357961.v810778
