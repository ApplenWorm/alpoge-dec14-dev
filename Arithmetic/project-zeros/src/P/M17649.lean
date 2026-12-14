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
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma w175930 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : w654877) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma w701050 (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma w556401 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = v777704 p * mono i a := by
  by_cases hp : p <;> simp [hp, w147641, w689352, w701050]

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
  obtain ⟨w996693⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun w996693 fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun w996693 fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine w987486 (w516496.w939384 (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (w996693 m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact w843220.const 0
    | right j => simpa [Fin.append_right] using w843220.const (ι := ι) (w996693 m j)
  · have hd : (Function.invFun w996693 fun j => Fin.append (Function.extend (e m) (g x) 0) (w996693 m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun w996693.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (w996693 m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def v076777 {w688233 E : Type} (f : (w688233 → F) → E → F) (y : w688233 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma w346093 {w688233 E : Type} (f : (w688233 → F) → E → F) (y : w688233 ⊕ E → F) : (v076777 f y).2 = 0 := by
  unfold v076777; split_ifs <;> rfl
lemma w860099 {w688233 E : Type} (i : ℕ) (f : (w688233 → F) → E → F) (c : w688233 → F) (a : E → F) :
    mono i (v076777 f (Sum.elim c a)) = v777704 (a = f c) := by
  by_cases h : a = f c <;> simp [v076777, h, w147641, w689352, w175930]

variable [V : Val] {ι w688233 E w865836 J : Type} {s i : ℕ}

lemma w678261 [Nonempty ι] [Fintype w865836] [Fintype E] {f : (w688233 → F) → E → F} (hf : w331486 V i (v076777 f))
    {cd : (ι → F) → w865836 → w688233 → F} (hc : ∀ b k, w843220 (cd · b k)) {Φ : (ι ⊕ w865836 × E → F) → w654877} (h : w516496 s Φ) :
    w516496 (card (w865836 × E) + (card w865836 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : w865836, w516496 1 fun y : ι ⊕ w865836 × E → F =>
      mono i (v076777 f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).w876644 Sum.inl
      · simpa using w843220.v910903 (Sum.inr (b, e) : ι ⊕ w865836 × E))
  refine w516496.mono (w481191 ((w613196 hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => v777704 (u = fun p : w865836 × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (w967944 (fun p : w865836 × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, w860099, w781523]
  congr 1
  exact w279204 ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma w000793 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) (Q : ℕ → Prop) :
    w516496 (4000 * (card J + 1)) fun x => v777704 (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, w843220 fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).w876644 Sum.inl
  have hO : ∀ k : Fin (l + 1), w843220 fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => w843220.v910903 _
  refine w550935 (w243959 (w782360 (w846913 hA hO) (w638728 hO fun z => v777704 (Q (w733006 z))))
    (fun x => w687516 (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨w348184 e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [w042790 hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma w966565 [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, w843220 (act · j)) (w573381 : ∀ j, w843220 (val · j))
    (ho : ∀ j, w843220 (out · j)) : w516496 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      v777704 (∀ o, out x o = v844889 (act x · = 1) (val x) (ε o)) := by
  refine w516496.mono (w709088 ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => w573381 j) (fun i _ => ho _)) ?_ fun x => w279204 ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [w268846] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [w268846] using H (ε.symm i)

omit V in
lemma w438174 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : v844889 (a · = 1) v n = 0 := by
  exact w944709 (V₀ := Val.v509967) (by unfold wt at h; convert h)

omit V in
lemma w434752 [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, v844889 (a · = 1) v (ε o) = v844889 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@w567012 Val.v509967 _ _ _ _ _ H]⟩
  have hr : v857391 (a · = 1) j < N :=
    lt_of_lt_of_le (w860225 (V₀ := Val.v509967) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [w329456 (V₀ := Val.v509967) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end w333723
end
end w357961.v810778
