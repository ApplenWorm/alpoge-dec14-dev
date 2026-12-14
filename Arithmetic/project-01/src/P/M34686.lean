import P.M76620

namespace w823596.w439952

abbrev w859196 (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev w697245 (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def v527414 (F : w859196 A) : Prop :=
  ∃ t : A → v425721, Computable (fun a => (t a).v775217) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace v527414

variable {F G : w859196 A}

theorem v712382 (h : v527414 F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : v527414 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : v527414 F) {g : B → A} (hg : Computable g) : v527414 fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem v910903 {i : A → ℕ} (hi : Computable i) : v527414 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), w686899.v756711 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem v284890 {i : A → ℕ} (hi : Computable i) : v527414 fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), w686899.v756711 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : v527414 F) (h' : v527414 G) : v527414 fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), w686899.v756711 (Computable.const 2) (w686899.v756711 ht hs),
    fun a Ω _ v => by simp only [h, h', v425721.eval]⟩

theorem mul (h : v527414 F) (h' : v527414 G) : v527414 fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), w686899.v756711 (Computable.const 3) (w686899.v756711 ht hs),
    fun a Ω _ v => by simp only [h, h', v425721.eval]⟩

theorem v480196 (h : v527414 F) : v527414 fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), w686899.v756711 (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, v425721.eval]⟩

theorem v308409 (h : v527414 F) : v527414 fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), w686899.v756711 (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, v425721.eval]⟩

theorem v121055 (h : v527414 F) (h' : v527414 G) : v527414 fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.v480196).v712382 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem v964276 (h : v527414 F) (h' : v527414 G) : v527414 fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.v308409).v712382 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem v665726 : v527414 fun (_ : A) Ω _ _ => (0 : Ω) :=
  (v284890 (Computable.const 0)).v712382 fun _ _ _ _ => Nat.cast_zero

theorem v122109 : v527414 fun (_ : A) Ω _ _ => (1 : Ω) :=
  (v284890 (Computable.const 1)).v712382 fun _ _ _ _ => Nat.cast_one

theorem v945294 {F : w859196 (A × B)} (h : v527414 F) {l : A → List B} (hl : Computable l) :
    v527414 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (w686899.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (v425721.nat 0).v775217)
      (w686899.v756711 (Computable.const 2) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [v425721.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem v967958 {F : w859196 (A × B)} (h : v527414 F) {l : A → List B} (hl : Computable l) :
    v527414 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (w686899.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).v775217 s))
      (s := fun _ => (v425721.nat 1).v775217)
      (w686899.v756711 (Computable.const 3) (w686899.v756711
        (ht.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [v425721.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : v527414 F) {n : A → ℕ} (hn : Computable n) : v527414 fun a Ω _ v => F a Ω v ^ n a :=
  (v967958 (h.comp (Computable.fst (β := ℕ))) (w686899.v377363 hn)).v712382 fun _ _ _ _ => by simp

theorem w431746 {F : A → w859196 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : v527414 fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    v527414 fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (v945294 h (w686899.v377363 hn)).v712382 fun _ _ _ _ => rfl

theorem w883779 {ι : Type} [Fintype ι] {F : ι → w859196 A} (h : ∀ i, v527414 (F i)) :
    v527414 fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, v527414 fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact v665726
  | insert i s hi ih => exact ((h i).add ih).v712382 fun _ _ _ _ => by rw [Finset.sum_insert hi]

end v527414

def w697402 (R : w697245 A) : Prop :=
  ∃ φ : A → w651995, Computable (fun a => (φ a).v775217) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).w165908 P O v

namespace w697402

variable {F G : w859196 A} {R S : w697245 A}

theorem w587039 (h : w697402 R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : w697402 S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : v527414 F) (h' : v527414 G) : w697402 fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), w686899.v756711 (Computable.const 0) (w686899.v756711 ht hs),
    fun a Ω _ P O v => by simp only [h, h', w651995.w165908]⟩

theorem v929462 (h : v527414 F) : w697402 fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), w686899.v756711 (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, w651995.w165908]⟩

theorem int (h : v527414 F) : w697402 fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), w686899.v756711 (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, w651995.w165908]⟩

theorem v560486 (h : w697402 R) : w697402 fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), w686899.v756711 (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, w651995.w165908]⟩

theorem v873474 (h : w697402 R) (h' : w697402 S) : w697402 fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), w686899.v756711 (Computable.const 4) (w686899.v756711 hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', w651995.w165908]⟩

theorem v458903 (h : w697402 R) (h' : w697402 S) : w697402 fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.v560486.v873474 h'.v560486).v560486.w587039 fun _ _ _ _ _ _ => by tauto

theorem v817128 (h : w697402 R) (h' : w697402 S) : w697402 fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.v873474 h'.v560486).v560486.w587039 fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : w697402 fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    w697402 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), w686899.v756711 (w686899.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem w092655 {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : w697402 fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    w697402 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.w587039 fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.w587039 fun a Ω _ P O v => ?_))).w587039 fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem w242823 {R : A → w697245 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : w697402 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    w697402 fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (w686899.foldr (w686899.v377363 hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).v775217 s))
      (s := fun _ => (w651995.eq (.nat 0) (.nat 0)).v775217)
      (w686899.v756711 (Computable.const 4) (w686899.v756711
        (hφ.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [w651995.w165908]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem w818259 {R : A → w697245 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : w697402 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    w697402 fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (w242823 (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.v560486).v560486.w587039 (by simp)

theorem w911100 {I : Type} [Finite I] {R : I → w697245 A} (h : ∀ i, w697402 (R i)) :
    w697402 fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, w697402 fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).w587039 (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq v527414.v665726 v527414.v665726).w587039 (by simp)
  | insert i s _ ih => exact ((h i).v873474 ih).w587039 (by simp)

end w697402

macro "w113447" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine v527414.v910903 ?_
    | refine v527414.mul ?_ ?_
    | refine v527414.add ?_ ?_
    | refine v527414.pow ?_ ?_
    | refine v527414.v964276 ?_ ?_
    | refine v527414.v480196 ?_
    | refine v527414.v308409 ?_
    | exact v527414.v665726
    | exact v527414.v122109
    | refine v527414.v284890 ?_
    | refine v527414.w431746 ?_ ?_
    | refine v527414.w883779 fun _ => ?_
    | refine w697402.v873474 ?_ ?_
    | refine w697402.v458903 ?_ ?_
    | refine w697402.v560486 ?_
    | refine w697402.eq ?_ ?_
    | refine w697402.v929462 ?_
    | refine w697402.int ?_
    | refine w697402.ex ?_
    | refine w697402.w092655 ?_
    | refine w697402.v817128 ?_ ?_
    | refine w697402.w242823 ?_ ?_
    | refine w697402.w818259 ?_ ?_
    | refine w697402.w911100 fun _ => ?_)))

def w632775 (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem w133077 : w697402 w632775 := by
  unfold w632775
  w113447

end w823596.w439952
