import P.M91169

set_option linter.unusedSectionVars false

namespace w823596

open w823596.K MvPolynomial

variable [Primcodable w340002] [w686899.w064767] {R : Type} [CommRing R] [Algebra R w340002] [w717198 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem w193074.v910903 (k : ι) : w193074 e fun (_ : A) _ x => x k :=
  fun n => w062698.v910903 (Computable.const (n k))

theorem w193074.v712382 (h : w193074 e F) (k : ∀ a i v, F a i v = G a i v) : w193074 e G :=
  fun n => (h n).v712382 fun _ _ _ => k _ _ _

theorem w193074.comp (h : w193074 e F) {g : B → A} (hg : Computable g) : w193074 e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem w193074.w220534 {c : A → R} (h : Computable fun a => algebraMap R w340002 (c a)) :
    w193074 e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => w062698.w220534 h

theorem w193074.v284890 {n : A → ℕ} (h : Computable n) : w193074 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => w062698.v284890 h

theorem w193074.int {n : A → ℤ} (h : Computable n) : w193074 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => w062698.int h

theorem w193074.v665726 : w193074 e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => w062698.v665726

theorem w193074.v122109 : w193074 e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => w062698.v122109

theorem w193074.v509348 (n : ℕ) [n.AtLeastTwo] :
    w193074 e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => w062698.v509348 _

theorem w193074.add (h : w193074 e F) (k : w193074 e G) : w193074 e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem w193074.mul (h : w193074 e F) (k : w193074 e G) : w193074 e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem w193074.v121055 (h : w193074 e F) (k : w193074 e G) : w193074 e fun a i v => F a i v - G a i v :=
  fun n => (h n).v121055 (k n)

theorem w193074.v964276 (h : w193074 e F) (k : w193074 e G) : w193074 e fun a i v => F a i v / G a i v :=
  fun n => (h n).v964276 (k n)

theorem w193074.v480196 (h : w193074 e F) : w193074 e fun a i v => -F a i v :=
  fun n => (h n).v480196

theorem w193074.v308409 (h : w193074 e F) : w193074 e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).v308409

theorem w193074.pow (h : w193074 e F) {n : A → ℕ} (hn : Computable n) : w193074 e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem w193074.v947633 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : w193074 e F) (k : w193074 e G) :
    w193074 e fun a i v => if q a then F a i v else G a i v :=
  fun n => w062698.v947633 hq (h n) (k n)

theorem w193074.v945294 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : w193074 e F) {l : A → List B}
    (hl : Computable l) : w193074 e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).v945294 hl

theorem w193074.v967958 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : w193074 e F) {l : A → List B}
    (hl : Computable l) : w193074 e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).v967958 hl

theorem w193074.w431746 {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : w193074 e F) {n : A → ℕ}
    (hn : Computable n) : w193074 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).w431746 hn

theorem w193074.w324982 {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : w193074 e F) {n : A → ℕ}
    (hn : Computable n) : w193074 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).w324982 hn

theorem w193074.w883779 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, w193074 e (F k)) :
    w193074 e fun a i v => ∑ k, F k a i v :=
  fun n => w062698.w883779 fun k => h k n

theorem w193074.w254771 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, w193074 e (F k)) :
    w193074 e fun a i v => ∏ k, F k a i v :=
  fun n => w062698.w254771 fun k => h k n

theorem w193074.eq (h : w193074 e F) (k : w193074 e G) : w895075 e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem w895075.congr (h : w895075 e P) (k : ∀ a i v, P a i v ↔ Q a i v) : w895075 e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem w895075.comp (h : w895075 e P) {g : B → A} (hg : Computable g) : w895075 e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem w895075.v771214 {q : A → Prop} (hq : ComputablePred q) : w895075 e fun a i (_ : ι → Ω i) => q a :=
  fun _ => w196953.v771214 hq

theorem w895075.v989340 (q : Prop) [Decidable q] : w895075 e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => w196953.v989340 q

theorem w895075.v560486 (h : w895075 e P) : w895075 e fun a i v => ¬ P a i v :=
  fun n => (h n).v560486

theorem w895075.v873474 (h : w895075 e P) (k : w895075 e Q) : w895075 e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).v873474 (k n)

theorem w895075.v458903 (h : w895075 e P) (k : w895075 e Q) : w895075 e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).v458903 (k n)

theorem w895075.v817128 (h : w895075 e P) (k : w895075 e Q) : w895075 e fun a i v => P a i v → Q a i v :=
  fun n => (h n).v817128 (k n)

theorem w895075.iff (h : w895075 e P) (k : w895075 e Q) : w895075 e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem w895075.w785399 {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : w895075 e P) {l : A → List B}
    (hl : Computable l) : w895075 e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).w785399 hl

theorem w895075.w474974 {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : w895075 e P) {l : A → List B}
    (hl : Computable l) : w895075 e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).w474974 hl

theorem w895075.w242823 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : w895075 e P) {n : A → ℕ}
    (hn : Computable n) : w895075 e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).w242823 hn

theorem w895075.w818259 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : w895075 e P) {n : A → ℕ}
    (hn : Computable n) : w895075 e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).w818259 hn

theorem w895075.w318767 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, w895075 e (P k)) :
    w895075 e fun a i v => ∀ k, P k a i v :=
  fun n => w196953.w318767 fun k => h k n

theorem w895075.w117924 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, w895075 e (P k)) :
    w895075 e fun a i v => ∃ k, P k a i v :=
  fun n => w196953.w117924 fun k => h k n

theorem w895075.v929462 {e : ∀ i, w340002 →+* Ω i} (h : w895075 (fun i => (e i).comp (algebraMap R w340002)) P) : w895075 e P :=
  fun n => (h n).v929462

theorem w895075.pull {J : Type 1} (h : w895075 e P) (s : J → I) :
    w895075 (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem w193074.v182645 (h : w193074 e F) (s : ι → κ) : w193074 e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem w895075.v182645 (h : w895075 e P) (s : ι → κ) : w895075 e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem w895075.v099498 [Finite ι] (h : w895075 e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    w196953 e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).w876644 (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (w686899.v456483 (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem w602885 {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : w196953 e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    w196953 e fun a i v => ∃ y, Q a i v y := by
  refine (h.w250460 (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [w311449 hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [w311449 hw]
    convert q using 2 with k
    rw [w623674 _ (hw.symm ▸ (ε k).2)]
    simp

theorem w895075.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : w895075 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    w895075 e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => w602885 ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem w895075.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : w895075 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    w895075 e fun a i x => ∀ y, P a i x y :=
  (w895075.ex (P := fun a i x y => ¬ P a i x y) h.v560486).v560486.congr fun _ _ _ => by simp

theorem w895075.w574912 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : w895075 e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    w895075 e fun a i x => ∃ y, P a i x y :=
  (w895075.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.v182645 fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem w895075.w366800 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : w895075 e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    w895075 e fun a i x => ∀ y, P a i x y :=
  (w895075.w574912 (P := fun a i x y => ¬ P a i x y) h.v560486).v560486.congr fun _ _ _ => by simp

theorem w895075.w292051 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : w895075 e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    w895075 e fun a i x => ∃ y, P a i x y :=
  (w895075.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem w895075.w212462 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : w895075 e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    w895075 e fun a i x => ∀ y, P a i x y :=
  (w895075.w292051 (P := fun a i x y => ¬ P a i x y) h.v560486).v560486.congr fun _ _ _ => by simp

theorem w895075.subst [Finite ι] (h : w895075 e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, w193074 e (t k)) :
    w895075 e fun a i x => P a i fun k => t k a i x :=
  (w895075.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((w895075.w318767 fun k => (w193074.v910903 (Sum.inr k : κ ⊕ ι)).eq ((ht k).v182645 Sum.inl)).v873474
      (h.v182645 Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem w895075.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, w193074 e fun a i x => s a i x k)
    (ht : ∀ k, w193074 e fun a i x => t a i x k) : w895075 e fun a i x => s a i x = t a i x :=
  (w895075.w318767 fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem w895075.v821038 [Finite κ] (s t : κ → ι) :
    w895075 e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  w895075.fun (fun k => w193074.v910903 (s k)) fun k => w193074.v910903 (t k)

theorem w895075.v343910 [Finite κ] (s : κ → ι) : w895075 e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  w895075.fun (t := fun _ _ _ => 0) (fun k => w193074.v910903 (s k)) fun _ => w193074.v665726

theorem w895075.v870094 [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, w193074 e fun a i x => s a i x k) (ht : ∀ k, w193074 e fun a i x => t a i x k) :
    w895075 e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  w895075.w574912 (P := fun a i x c => s a i x = c • t a i x)
    (w895075.fun (fun k => (hs k).v182645 some) fun k => (w193074.v910903 none).mul ((ht k).v182645 some))

omit [Primcodable w340002] [w686899.w064767] in
theorem w711004 {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem w895075.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : w895075 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : w895075 e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : w196953 e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.v099498 (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact w686899.add (Computable.const _) (w686899.add (w686899.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : w196953 e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    w196953.w818259 (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (w196953.w318767 fun k => (w062698.v910903 (Computable.const _)).eq (w062698.v910903 (w686899.add (Computable.const _)
        (w686899.add (w686899.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (w602885 ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.v817128 h2).v560486).v560486
  refine (h3.w250460 (w686899.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (w711004 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [w311449 hw] at q
    exact ⟨fun j k => v987712 w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [w311449 hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have w066881 : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, w623674 _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, w066881]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact w193074.v910903 _ | exact w193074.v665726 | exact w193074.v122109 | exact w193074.v509348 _
  | refine w193074.add ?_ ?_ | refine w193074.v121055 ?_ ?_ | refine w193074.mul ?_ ?_ | refine w193074.v964276 ?_ ?_
  | refine w193074.v480196 ?_ | refine w193074.v308409 ?_ | refine w193074.pow ?_ (Computable.const _)
  | refine w193074.w883779 fun _ => ?_ | refine w193074.w254771 fun _ => ?_)

macro "w919837" : tactic => `(tactic| repeat' first
  | assumption | exact w895075.v821038 _ _ | exact w895075.v343910 _
  | refine w895075.v560486 ?_ | refine w895075.v873474 ?_ ?_ | refine w895075.v458903 ?_ ?_ | refine w895075.iff ?_ ?_
  | refine w895075.v817128 ?_ ?_ | refine w895075.w366800 ?_ | refine w895075.w574912 ?_ | refine w895075.w212462 ?_
  | refine w895075.w292051 ?_ | refine w895075.all ?_ | refine w895075.ex ?_
  | refine w895075.w318767 fun _ => ?_ | refine w895075.w117924 fun _ => ?_ | exact w895075.v989340 _)

example : w895075 e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  w919837

end w823596
