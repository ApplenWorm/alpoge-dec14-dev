module

public import P.M71847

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
variable [Val]

lemma w195602 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, w843220 (a · i)) → (∀ i, w843220 (b · i)) → (∀ i, w843220 (c · i)) → w843220 ci →
    w516496 (6 * n + 1) fun x => v777704 (w733006 (c x) = w733006 (a x) + w733006 (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (w722664 hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [w410035]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, w843220 fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => w843220.v910903 _
    refine (((((w722664 (v false) ((ha 0).w876644 Sum.inl) ((hb 0).w876644 Sum.inl)
      fun y p q => y = p + q).v873474
      (w722664 (v false) (v true) ((ha 0).w876644 Sum.inl) fun y z p => y = 0 → z = p)).v873474
      ((w722664 (v false) (v true) (hi.w876644 Sum.inl) fun y z i => y = 1 → z = i).v873474
      (w722664 ((hc 0).w876644 Sum.inl) (v false) (hi.w876644 Sum.inl) fun r y i => r = y + i))).v873474
      (ih (fun i => (ha i.succ).w876644 Sum.inl) (fun i => (hb i.succ).w876644 Sum.inl)
        (fun i => (hc i.succ).w876644 Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, w733006 d = (d 0).val + 2 * w733006 fun i => d i.succ := fun d => by
      rw [w410035, w410035, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (w733006 fun i => a x i.succ) = A, (w733006 fun i => b x i.succ) = B,
      (w733006 fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have w475049 : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := w475049 p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def w130284 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma w419078 {J : Type} [Fintype J] (S : J → Prop) : w130284 S (card J) = #{j | S j} := by
  simp [w130284]

private lemma w634222 {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    w130284 S (t + 1) = w130284 S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [w130284, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma w646692 {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, w843220 (act · j))
    (hr : ∀ t k, w843220 (r · t k)) :
    w516496 ((card J + 1) * (6 * w + 1)) fun x =>
      v777704 (∀ t, w733006 (r x t) = w130284 (act x · = 1) t) := by
  refine w550935 (w987486 (w782360 (w195602 w (fun _ => w843220.const 0) (fun _ => w843220.const 0) (hr 0)
    (w843220.const 0)) (w624417 fun t : Fin (card J) => w195602 w (hr t.castSucc) (fun _ => w843220.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => w279204 ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, w733006 (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [w410035]
  have w573381 : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : w130284 (act x · = 1) 0 = 0 := by simp [w130284]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, w634222, Fin.val_castSucc, w573381]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, w634222, w573381, Fin.val_castSucc]; split_ifs <;> rfl

lemma v609140 {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → w654877) :
    ∑ u : J → V, v777704 ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [w689352, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [w147641, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma w134744 {ι : Type} {s : ℕ} {Φ : (ι → F) → w654877} (h : w646382 s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : w654877) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma w148055 {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → w654877} (h : w646382 s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : w654877) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := w134744 h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, w968454]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma w584906 {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma w175212 (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ w356495 : (Fin 3 → F) × SignType, (if (v777704 (ρ w356495.1 = w356495.2) : F) = 1 then
      ((if y = w356495.1 then w356495.2 else 1 : SignType) : w654877) else 1) = (ρ y : w654877) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v w573381 =>
      prod_eq_one fun sg _ => by simp [Ne.symm w573381],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [v777704, Ne.symm hsg]]
  simp [v777704]

theorem w528417 : w824982 := w423354
theorem w909573 : w321537 := w481929
theorem w709088 : v296077 := fun ι J Kv _ _ σ n act val out w513829 ha w573381 ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact w987486 w051011 fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have w302158 : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have w660186 : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have w320296 : ∀ {m}, m < 2 ^ (σ + 1) → w733006 (w687516 (σ + 1) m) = m := w042790
  have w296646 : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → w687516 (σ + 1) m = w687516 (σ + 1) m' →
      m = m' := fun h h' e => (w320296 h).symm.trans ((congrArg w733006 e).trans (w320296 h'))
  have w127435 : ∀ j, w687516 (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg w733006 h; rw [w320296 (hl j)] at this; simp [w410035] at this
  have w047994 := w646692 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).w876644 Sum.inl) fun t k => w843220.v910903 (Sum.inr (Sum.inl (t, k)))
  have w260135 := w624417 fun i : Fin n => w285766.w452360 (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => w843220.const (w687516 (σ + 1) i k))
    (fun k => w843220.v910903 (Sum.inr (Sum.inl (Fin.last _, k)))) (w843220.const 0)
    (w843220.v910903 (Sum.inr (Sum.inr i)))
  have w645496 := w624417 fun p : Fin n × Kv =>
    w722664 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (w843220.v910903 (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).w876644 Sum.inl) (w843220.v910903 (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine w550935 ((((w047994.v873474 w260135).v873474 w645496).v873474
    (w481929 _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else w687516 (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (w687516 (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using w513829) (by
        rintro (j | i) (k | k)
        exacts [w843220.v910903 _, ((ha j).w876644 Sum.inl).map fun a =>
          (if a = 1 then 0 else w687516 (σ + 1) (e j + 1)) k, w843220.const _, w843220.const _])
      (by rintro (j | i) k; exacts [(w573381 j k).w876644 _, (ho i k).w876644 _]))).elim
    (fun x => Sum.elim (fun p => w687516 (σ + 1) (w130284 (act x · = 1) p.1) p.2) fun i : Fin n =>
      v777704 ((i : ℕ) < w130284 (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, w302158]
    have cl : ∀ t, w130284 (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have w690960 : ∀ j, v857391 (act x · = 1) j = w130284 (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => w687516 (σ + 1) (w130284 (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (w323031 ((h1 p.1).trans (w320296 (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => v777704 ((i : ℕ) < w130284 (act x · = 1) (card J)) :=
        funext fun i => by rw [w381184, h2, h1, w320296 (w660186 i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < w130284 (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := w557839 (by rwa [w419078] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, w690960])
        rw [← hj, w329456 (S := (act x · = 1)) hS]; exact this.symm
      · rw [w944709 (by rw [← w419078]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => w320296 (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [w320296 (w660186 i), w320296 (cl _), Fin.val_last]; exact w381184.1 rfl
      · rw [ho i, w944709 (by rw [← w419078]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, w302158] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := w165958 (S := (act x · = 1)) hS hS' (w296646 (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (w127435 j')
        · exact absurd he.2 (w127435 j)
        · obtain rfl := e.injective (Fin.ext (by simpa using w296646 (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact w127435 j he.2
        rw [ho, ← w296646 (cl _) (w660186 i') (by simpa [hS] using he.1), ← w690960,
          w329456 (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact w127435 j' he.2.symm
        rw [ho, w296646 (w660186 i) (cl _) (by simpa [hS] using he.1), ← w690960,
          w329456 (S := (act x · = 1)) hS]
      · rw [Fin.ext (w296646 (w660186 i) (w660186 i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem w771234 : v228379 := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨w166801, hc1, w009678⟩ := w510492 (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => w843220.v910903 _) fun j _ => by cases j <;> exact w843220.v910903 _
  refine ⟨_, inferInstance, _, ?_, w797114.mono (w797114.sum (w797114.mul hc1 (w797114.loc (w613196 fun i =>
    w613196 fun w356495 : (Fin 3 → F) × SignType => w972551 (w843220.v910903 (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, w356495)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = w356495.1 then w356495.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have w459039 : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have w367924 : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, w282888⟩ := w148055 (S := v188849 T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((v188849 T × P) ⊕ A ↪ v188849 (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (v777704 (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [w282888]
  refine Eq.trans ?_ (v609140
    (fun p : v188849 T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : v188849 T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : w654877))
  rw [← w058609]
  refine sum_congr rfl fun u _ => ?_
  rw [w009678 _ ?_, show ∀ f : v188849 T × Fin (s + 1) → w654877, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (w279204 (w584906 code
      (fun p : v188849 T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => w175212 _ _)
  · exact fun g i => rfl
theorem v708981 : w675393 := w797114

end
end w357961.v810778
