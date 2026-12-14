import P.M76620

namespace w823596

abbrev w209874 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev v412880 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem v425721.w626759 : ∀ {a b : v425721}, a.v775217 = b.v775217 → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [v425721.v775217]
  | nat i => intro b h; cases b <;> simp_all [v425721.v775217]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [v425721.v775217] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [v425721.v775217] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [v425721.v775217] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [v425721.v775217] at h
    rw [ih h]

theorem w651995.w626759 : ∀ {a b : w651995}, a.v775217 = b.v775217 → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [v425721.w626759 h.1, v425721.w626759 h.2]
  | base a =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [v425721.w626759 h]
  | int a =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [v425721.w626759 h]
  | not a ih =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [ih h]
  | w876644 l a ih =>
    intro b h; cases b <;> simp [w651995.v775217] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def w239940 (F : v412880 A) : Prop :=
  ∃ t : A → v425721, Computable (fun a => (t a).v775217) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace w239940

variable {F G : v412880 A}

theorem v712382 (h : w239940 F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : w239940 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : w239940 F) {g : B → A} (hg : Computable g) : w239940 fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem v910903 {i : A → ℕ} (hi : Computable i) : w239940 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), w686899.v756711 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem v284890 {i : A → ℕ} (hi : Computable i) : w239940 fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), w686899.v756711 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : w239940 F) (h' : w239940 G) : w239940 fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), w686899.v756711 (Computable.const 2) (w686899.v756711 ht hs),
    fun a p _ v => by simp only [h, h', v425721.eval]⟩

theorem mul (h : w239940 F) (h' : w239940 G) : w239940 fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), w686899.v756711 (Computable.const 3) (w686899.v756711 ht hs),
    fun a p _ v => by simp only [h, h', v425721.eval]⟩

theorem v480196 (h : w239940 F) : w239940 fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), w686899.v756711 (Computable.const 4) ht,
    fun a p _ v => by simp only [h, v425721.eval]⟩

theorem v308409 (h : w239940 F) : w239940 fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), w686899.v756711 (Computable.const 5) ht,
    fun a p _ v => by simp only [h, v425721.eval]⟩

theorem v121055 (h : w239940 F) (h' : w239940 G) : w239940 fun a p _ v => F a p v - G a p v :=
  (h.add h'.v480196).v712382 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem v964276 (h : w239940 F) (h' : w239940 G) : w239940 fun a p _ v => F a p v / G a p v :=
  (h.mul h'.v308409).v712382 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem v665726 : w239940 fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (v284890 (Computable.const 0)).v712382 fun _ _ _ _ => Nat.cast_zero

theorem v122109 : w239940 fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (v284890 (Computable.const 1)).v712382 fun _ _ _ _ => Nat.cast_one

theorem v509348 (n : ℕ) [n.AtLeastTwo] : w239940 fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  v284890 (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : w239940 fun a p _ _ => (i a : PadicAlgCl p) :=
  ((v284890 (w686899.v200066 hi)).v121055 (v284890 (w686899.v200066 (w686899.w360408 hi)))).v712382 fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem v947633 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : w239940 F) (h' : w239940 G) :
    w239940 fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (w686899.v947633 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem v945294 {F : v412880 (A × B)} (h : w239940 F) {l : A → List B} (hl : Computable l) :
    w239940 fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (w686899.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (v425721.nat 0).v775217)
      (w686899.v756711 (Computable.const 2) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [v425721.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem v967958 {F : v412880 (A × B)} (h : w239940 F) {l : A → List B} (hl : Computable l) :
    w239940 fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (w686899.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (v425721.nat 1).v775217)
      (w686899.v756711 (Computable.const 3) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [v425721.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : w239940 F) {n : A → ℕ} (hn : Computable n) : w239940 fun a p _ v => F a p v ^ n a :=
  (v967958 (h.comp (Computable.fst (β := ℕ))) (w686899.v377363 hn)).v712382 fun _ _ _ _ => by simp

theorem w431746 {F : v412880 (A × ℕ)} (h : w239940 F) {n : A → ℕ} (hn : Computable n) :
    w239940 fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (v945294 h (w686899.v377363 hn)).v712382 fun _ _ _ _ => rfl

theorem w883779 {ι : Type} [Fintype ι] {F : ι → v412880 A} (h : ∀ i, w239940 (F i)) :
    w239940 fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, w239940 fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact v665726
  | insert i s hi ih => exact ((h i).add ih).v712382 fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem w254771 {ι : Type} [Fintype ι] {F : ι → v412880 A} (h : ∀ i, w239940 (F i)) :
    w239940 fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, w239940 fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact v122109
  | insert i s hi ih => exact ((h i).mul ih).v712382 fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : w239940 F) (h' : w239940 G) : v750849 fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), w686899.v756711 (Computable.const 0) (w686899.v756711 ht hs),
    fun a p _ v => by simp only [h, h', w651995.v795985]⟩

theorem v929462 (h : w239940 F) :
    v750849 fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), w686899.v756711 (Computable.const 1) ht,
    fun a p _ v => by simp only [h, w651995.v795985]⟩

theorem v179993 (h : w239940 F) :
    v750849 fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), w686899.v756711 (Computable.const 2) ht,
    fun a p _ v => by simp only [h, w651995.v795985]⟩

end w239940

end w823596
