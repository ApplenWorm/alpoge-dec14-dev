import P.M67081

set_option linter.unusedSectionVars false

namespace w823596

open w823596.K MvPolynomial

variable [Primcodable w340002] [w686899.w064767] {R : Type} [CommRing R] [Algebra R w340002] [w717198 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def w965372 (x : w340002 × List ℤ) : w048350 :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + w454763.ev (x.2.map fun n : ℤ => (n : w340002)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem w054431 : Function.Surjective w965372 := by
  rintro ⟨z, g, hg, hz⟩
  have e : w454763.w455305 ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, w454763.w754443, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, w454763.w534121, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem w316704 : Computable fun x => algebraMap w048350 w340002 (w965372 x) := by
  have t : ComputablePred fun x : w340002 × List ℤ =>
      x.1 ^ x.2.length + w454763.ev (x.2.map fun n : ℤ => (n : w340002)) x.1 = 0 := by
    unfold w454763.ev
    exact w686899.w432057 (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (w686899.v947633 t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold w965372
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + w454763.w455305 x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [w454763.w754443, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, w454763.w534121, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : w717198 w048350 where
  w685942 n := w965372 ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := w054431 x; ⟨Encodable.encode y, by simpa using h⟩
  comp := w316704.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem w062698.v910903 {n : A → ℕ} (h : Computable n) : w062698 e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), w686899.v756711 (Computable.const 0) (w686899.mul (Computable.const 2) h),
    fun _ _ _ => by simp [v425721.eval, v888235]⟩

theorem w062698.v712382 (h : w062698 e F) (k : ∀ a i v, F a i v = G a i v) : w062698 e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem w062698.comp (h : w062698 e F) {g : B → A} (hg : Computable g) : w062698 e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem w062698.w220534 {c : A → R} (h : Computable fun a => algebraMap R w340002 (c a)) :
    w062698 e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := w454763.w658861
    (r := fun x : A × ℕ => algebraMap R w340002 (w685942 x.2) = algebraMap R w340002 (c x.1))
    (w686899.w432057 (w717198.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (w717198.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), w686899.v756711 (Computable.const 0)
    (w686899.add (w686899.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [v425721.eval, v888235, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, w717198.inj (k₂ a)]

theorem w062698.v284890 {n : A → ℕ} (h : Computable n) : w062698 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), w686899.v756711 (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem w062698.v665726 : w062698 e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (w062698.v284890 (Computable.const 0)).v712382 fun _ _ _ => Nat.cast_zero

theorem w062698.v122109 : w062698 e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (w062698.v284890 (Computable.const 1)).v712382 fun _ _ _ => Nat.cast_one

theorem w062698.v509348 (n : ℕ) [n.AtLeastTwo] :
    w062698 e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (w062698.v284890 (Computable.const n)).v712382 fun _ _ _ => Nat.cast_ofNat

theorem w062698.add (h : w062698 e F) (k : w062698 e G) : w062698 e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), w686899.v756711 (Computable.const 2) (w686899.v756711 ht hs),
    fun a i v => by simp only [h, k, v425721.eval]⟩

theorem w062698.mul (h : w062698 e F) (k : w062698 e G) : w062698 e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), w686899.v756711 (Computable.const 3) (w686899.v756711 ht hs),
    fun a i v => by simp only [h, k, v425721.eval]⟩

theorem w062698.v480196 (h : w062698 e F) : w062698 e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), w686899.v756711 (Computable.const 4) ht,
    fun a i v => by simp only [h, v425721.eval]⟩

theorem w062698.v308409 (h : w062698 e F) : w062698 e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), w686899.v756711 (Computable.const 5) ht,
    fun a i v => by simp only [h, v425721.eval]⟩

theorem w062698.v121055 (h : w062698 e F) (k : w062698 e G) : w062698 e fun a i v => F a i v - G a i v :=
  (h.add k.v480196).v712382 fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem w062698.v964276 (h : w062698 e F) (k : w062698 e G) : w062698 e fun a i v => F a i v / G a i v :=
  (h.mul k.v308409).v712382 fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem w062698.int {n : A → ℤ} (h : Computable n) : w062698 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((w062698.v284890 (w686899.v200066 h)).v121055 (w062698.v284890 (w686899.v200066 (w686899.w360408 h)))).v712382 fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem w062698.v947633 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : w062698 e F) (k : w062698 e G) :
    w062698 e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (w686899.v947633 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem w062698.v945294 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : w062698 e F) {l : A → List B}
    (hl : Computable l) : w062698 e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (w686899.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (v425721.nat 0).v775217)
      (w686899.v756711 (Computable.const 2) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [v425721.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem w062698.v967958 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : w062698 e F) {l : A → List B}
    (hl : Computable l) : w062698 e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (w686899.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (v425721.nat 1).v775217)
      (w686899.v756711 (Computable.const 3) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [v425721.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem w062698.pow (h : w062698 e F) {n : A → ℕ} (hn : Computable n) : w062698 e fun a i v => F a i v ^ n a :=
  (w062698.v967958 (h.comp (Computable.fst (β := ℕ))) (w686899.v377363 hn)).v712382 fun _ _ _ => by simp

theorem w062698.w431746 {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : w062698 e F) {n : A → ℕ}
    (hn : Computable n) : w062698 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (w062698.v945294 h (w686899.v377363 hn)).v712382 fun _ _ _ => rfl

theorem w062698.w324982 {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : w062698 e F) {n : A → ℕ}
    (hn : Computable n) : w062698 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (w062698.v967958 h (w686899.v377363 hn)).v712382 fun _ _ _ => rfl

theorem w062698.w883779 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, w062698 e (F k)) :
    w062698 e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, w062698 e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact w062698.v665726
  | cons k s hk ih => exact ((h k).add ih).v712382 fun _ _ _ => by rw [Finset.sum_cons]

theorem w062698.w254771 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, w062698 e (F k)) :
    w062698 e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, w062698 e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact w062698.v122109
  | cons k s hk ih => exact ((h k).mul ih).v712382 fun _ _ _ => by rw [Finset.prod_cons]

theorem w062698.eq (h : w062698 e F) (k : w062698 e G) : w196953 e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), w686899.v756711 (Computable.const 0) (w686899.v756711 ht hs),
    fun a i v => by simp only [h, k, w651995.w165908]⟩

theorem w196953.congr (h : w196953 e P) (k : ∀ a i v, P a i v ↔ Q a i v) : w196953 e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem w196953.comp (h : w196953 e P) {g : B → A} (hg : Computable g) : w196953 e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem w196953.v771214 {q : A → Prop} (hq : ComputablePred q) : w196953 e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((w062698.v947633 hq w062698.v665726 w062698.v122109).eq w062698.v665726).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem w196953.v989340 (q : Prop) [Decidable q] : w196953 e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (w062698.v665726.eq w062698.v665726).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (w062698.v122109.eq w062698.v665726).congr fun _ _ _ => by simp [h]

theorem w196953.v560486 (h : w196953 e P) : w196953 e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), w686899.v756711 (Computable.const 3) ht,
    fun a i v => by simp only [h, w651995.w165908]⟩

theorem w196953.v873474 (h : w196953 e P) (k : w196953 e Q) : w196953 e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), w686899.v756711 (Computable.const 4) (w686899.v756711 ht hs),
    fun a i v => by simp only [h, k, w651995.w165908]⟩

theorem w196953.v458903 (h : w196953 e P) (k : w196953 e Q) : w196953 e fun a i v => P a i v ∨ Q a i v :=
  (h.v560486.v873474 k.v560486).v560486.congr fun _ _ _ => by tauto

theorem w196953.v817128 (h : w196953 e P) (k : w196953 e Q) : w196953 e fun a i v => P a i v → Q a i v :=
  (h.v873474 k.v560486).v560486.congr fun _ _ _ => by tauto

theorem w196953.iff (h : w196953 e P) (k : w196953 e Q) : w196953 e fun a i v => P a i v ↔ Q a i v :=
  ((h.v817128 k).v873474 (k.v817128 h)).congr fun _ _ _ => by tauto

theorem w196953.w785399 {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : w196953 e P) {l : A → List B}
    (hl : Computable l) : w196953 e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (w686899.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (w651995.eq (.nat 0) (.nat 0)).v775217)
      (w686899.v756711 (Computable.const 4) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [w651995.w165908]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem w196953.w474974 {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : w196953 e P) {l : A → List B}
    (hl : Computable l) : w196953 e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.v560486.w785399 hl).v560486.congr fun _ _ _ => by simp

theorem w196953.w242823 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : w196953 e P) {n : A → ℕ}
    (hn : Computable n) : w196953 e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.w785399 (w686899.v377363 hn)).congr fun _ _ _ => by simp

theorem w196953.w818259 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : w196953 e P) {n : A → ℕ}
    (hn : Computable n) : w196953 e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.w474974 (w686899.v377363 hn)).congr fun _ _ _ => by simp

theorem w196953.w318767 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, w196953 e (P k)) :
    w196953 e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, w196953 e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (w062698.v665726.eq w062698.v665726).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).v873474 ih).congr fun _ _ _ => by simp

theorem w196953.w117924 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, w196953 e (P k)) :
    w196953 e fun a i v => ∃ k, P k a i v :=
  (w196953.w318767 fun k => (h k).v560486).v560486.congr fun _ _ _ => by simp

omit [Primcodable w340002] [w686899.w064767] in
theorem w618087 {φ : A → w651995} (hφ : Computable fun a => (φ a).v775217) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → w651995, Computable (fun a => (ψ a).v775217) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).w165908 ∅ ∅ w ↔ (φ a).w165908 ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .w876644 ((List.range ((φ a).v775217 + 1)).map fun j => g (a, j)) (φ a),
    w686899.v756711 (Computable.const 6) (w686899.v756711 (w686899.v299010
      (w686899.map (w686899.v377363 (w686899.v639272 hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [w651995.w165908]
      exact w454465.w727958 _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable w340002] [w686899.w064767] in
theorem w592349 {K : Type} [Field K] (n : ℕ) (φ : w651995) (v : ℕ → K) :
    (w651995.ex^[n] φ).w165908 ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.w165908 ∅ ∅ (v987712 w v) := by
  induction n generalizing φ with
  | zero => simp [w063139]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [w900974]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [w900974] at hx⟩

theorem w196953.v929462 {e : ∀ i, w340002 →+* Ω i} (h : w196953 (fun i => (e i).comp (algebraMap R w340002)) P) : w196953 e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := w618087 hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R w340002 (w685942 (x.2 / 2))) + 1)
    (w686899.v947633 (w686899.w432057 (by fun_prop) (by fun_prop)) Computable.snd (w686899.add (w686899.mul (Computable.const 2)
      (w686899.v299010 (w717198.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [v888235, c, if_true]
  · simp only [v888235, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [w685942]

theorem w196953.pull {J : Type 1} (h : w196953 e P) (s : J → I) :
    w196953 (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem w196953.w876644 (h : w196953 e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    w196953 e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := w618087 hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (w686899.v947633 (w686899.w432057 (by fun_prop) (by fun_prop))
      (w686899.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [v888235, c]

theorem w196953.w250460 (h : w196953 e P) {n : A → ℕ} (hn : Computable n) :
    w196953 e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (v987712 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := w618087 hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (w686899.v947633 (w686899.w432057 (by fun_prop) (by fun_prop))
      (w686899.v947633 (w686899.w919419 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => w651995.ex^[n a] (ψ a), (w686899.iterate (h := fun _ c => Nat.pair 5 c)
    (w686899.v756711 (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, w651995.v775217]
  · beta_reduce
    rw [w592349]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [v888235, if_pos c, w623674 _ (hw ▸ d), w623674 _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [w311449 hw, v888235, if_pos c, v888235, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← w311449 hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [w311449 hw, v888235, if_neg c, v888235, if_neg c]

theorem w196953.w917000 (h : w196953 e P) {n : A → ℕ} (hn : Computable n) :
    w196953 e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (v987712 w v) :=
  (h.v560486.w250460 hn).v560486.congr fun _ _ _ => by simp

end w823596
