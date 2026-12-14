import P.M77592
import P.M05828

namespace w823596

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def v987712 {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem w063139 {Ω : Type} (v : ℕ → Ω) : v987712 [] v = v := by
  funext i; simp [v987712]

theorem w900974 {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    v987712 (x :: w) v = fun i => Nat.casesOn i x (v987712 w v) := by
  funext i; cases i <;> simp [v987712]

theorem w623674 {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    v987712 w v i = w[i] := by
  simp [v987712, h]

theorem w311449 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    v987712 w v (n + i) = v i := by
  subst h; simp [v987712]

theorem v750849.w587039 (h : v750849 P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    v750849 Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem v750849.v560486 (h : v750849 P) : v750849 fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), w686899.v756711 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, w651995.v795985]⟩

theorem v750849.v873474 (h : v750849 P) (h' : v750849 Q) :
    v750849 fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), w686899.v756711 (Computable.const 4) (w686899.v756711 hφ hψ),
    fun a p _ v => by simp only [h, h', w651995.v795985]⟩

theorem v750849.comp {B : Type} [Primcodable B] (h : v750849 P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    v750849 fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .w876644 (l b) (φ (g b)),
    w686899.v756711 (Computable.const 6) (w686899.v756711 (w686899.v299010 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, w651995.v795985]⟩

theorem v750849.index {B : Type} [Primcodable B] (h : v750849 P) {g : B → A}
    (hg : Computable g) : v750849 fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem v750849.const {q : A → Prop} (hq : ComputablePred q) :
    v750849 fun a _ _ _ => q a := by
  classical
  exact ((w239940.v947633 hq w239940.v665726 w239940.v122109).eq w239940.v665726).w587039 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem w042675 (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : w651995) (v : ℕ → PadicAlgCl p) :
    (w651995.ex^[n] φ).v795985 p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.v795985 p (v987712 w v) := by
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

theorem v750849.w250460 (h : v750849 P) {n : A → ℕ} (hn : Computable n) :
    v750849 fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (v987712 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => w651995.ex^[n a] (φ a), (w686899.iterate (h := fun _ c => Nat.pair 5 c)
    (w686899.v756711 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, w042675]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, w651995.v775217]

theorem v750849.w785399 {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : v750849 R)
    {l : A → List B} (hl : Computable l) :
    v750849 fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (w686899.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).v775217 s))
      (s := fun _ => (w651995.eq (.nat 0) (.nat 0)).v775217)
      (w686899.v756711 (Computable.const 4) (w686899.v756711
        (hφ.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [w651995.v795985]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem v750849.v458903 (h : v750849 P) (h' : v750849 Q) :
    v750849 fun a p _ v => P a p v ∨ Q a p v :=
  (h.v560486.v873474 h'.v560486).v560486.w587039 fun _ _ _ _ => by tauto

theorem v750849.v817128 (h : v750849 P) (h' : v750849 Q) :
    v750849 fun a p _ v => P a p v → Q a p v :=
  (h.v873474 h'.v560486).v560486.w587039 fun _ _ _ _ => by tauto

theorem v750849.iff (h : v750849 P) (h' : v750849 Q) :
    v750849 fun a p _ v => P a p v ↔ Q a p v :=
  ((h.v817128 h').v873474 (h'.v817128 h)).w587039 fun _ _ _ _ => by tauto

theorem v750849.w917000 (h : v750849 P) {n : A → ℕ} (hn : Computable n) :
    v750849 fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (v987712 w v) :=
  (h.v560486.w250460 hn).v560486.w587039 fun _ _ _ _ => by simp

theorem v750849.w474974 {B : Type} [Primcodable B] {R : w209874 (A × B)} (h : v750849 R)
    {l : A → List B} (hl : Computable l) : v750849 fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.v560486.w785399 hl).v560486.w587039 fun _ _ _ _ => by simp

theorem v750849.w242823 {R : w209874 (A × ℕ)} (h : v750849 R) {n : A → ℕ} (hn : Computable n) :
    v750849 fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.w785399 (w686899.v377363 hn)).w587039 fun _ _ _ _ => by simp

theorem v750849.w818259 {R : w209874 (A × ℕ)} (h : v750849 R) {n : A → ℕ} (hn : Computable n) :
    v750849 fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.w474974 (w686899.v377363 hn)).w587039 fun _ _ _ _ => by simp

theorem v750849.w911100 {ι : Type} [Finite ι] {R : ι → w209874 A} (h : ∀ i, v750849 (R i)) :
    v750849 fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, v750849 fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).w587039 fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (w239940.v665726.eq w239940.v665726).w587039 fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).v873474 ih).w587039 fun _ _ _ _ => by simp

theorem v750849.w481517 {ι : Type} [Finite ι] {R : ι → w209874 A} (h : ∀ i, v750849 (R i)) :
    v750849 fun a p _ v => ∃ i, R i a p v :=
  (v750849.w911100 fun i => (h i).v560486).v560486.w587039 fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def w467044 {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem w694792 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    w467044 n u = fun z => aeval z g := by
  funext z
  by_cases w586492 : g = 0
  · subst w586492
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt w586492).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem w239940.w467044 {F : v412880 A} (h : w239940 F) {n : A → ℕ} (hn : Computable n) :
    w239940 fun a p _ v => w467044 (n a) v (F a p v) :=
  w239940.w431746 ((w239940.v910903 Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem v750849.w994933 {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : v750849 fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : v750849 fun a p _ v => R a p (w467044 (n a) v) fun i => v (n a + i)) :
    v750849 fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((w239940.v910903 Computable.snd).v929462.v873474 hC).w242823 hn).v873474 hR).w250460 hn).w587039
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have w734129 : ∀ i < n a, v987712 w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => w734129 i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [w694792 hd w734129, w311449 hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have w734129 : ∀ i < n a, v987712 ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [w623674 _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (w734129 i hi).symm⟩, (w734129 i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [w694792 hg w734129, w311449 hw] using h2

theorem v750849.w400345 {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : v750849 fun a p _ v => R a p (w467044 (n a) v) fun i => v (n a + i)) :
    v750849 fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (v750849.w994933 hn (C := fun _ _ _ _ z => z = z)
    ((w239940.v910903 Computable.snd).eq (w239940.v910903 Computable.snd)) hR).w587039 fun _ _ _ _ => by simp

end

theorem w373647 :
    v750849 fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ v050344 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := v750849.w400345 (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((w239940.v910903 (by fun_prop)).w467044 Computable.fst).eq
      ((w239940.v910903 (by fun_prop)).pow Computable.fst))
  have h2 := v750849.w400345 (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((w239940.v910903 (by fun_prop)).w467044 (by fun_prop)).eq w239940.v665726).v873474
      (((w239940.v910903 (by fun_prop)).w467044 (by fun_prop)).eq w239940.v665726).v560486)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := w686899.v206528 Computable.fst
  have h3 := v750849.w400345 hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((w239940.v910903 (w686899.add hn (Computable.const 0))).w467044 hn).eq
        (w239940.v910903 (w686899.add hn (w686899.add (Computable.const 2) (w686899.v206528 Computable.snd))))).v873474
      (((w239940.v910903 (w686899.add hn (Computable.const 1))).w467044 hn).eq
        (w239940.v910903 (w686899.add hn (w686899.add (Computable.const 2) (w686899.snd Computable.snd))))))
  refine ((h1.v873474 (h2.v560486.v873474 (h3.w785399 Computable.snd))).w250460 (Computable.const 2)).w587039
    fun a p _ v => ?_
  rw [w732419.w941050 a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨v987712 w v 0, v987712 w v 1, by simpa only [w311449 hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [w311449 (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem w462373 :
    v750849 fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := v750849.w994933 (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((w239940.v910903 Computable.snd).eq w239940.v665726).v458903
      (((w239940.v509348 2).pow (w686899.mul (w686899.snd (w686899.v206528 Computable.fst))
        (w686899.v121055 (w686899.snd Computable.fst) Computable.snd))).v964276 (w239940.v910903 Computable.snd)).v179993.v560486)
    (((w239940.v910903 (w686899.add Computable.snd (Computable.const 0))).w467044 Computable.snd).eq
      ((w239940.v910903 (w686899.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.w818259 (n := fun a => a.1 + 1) (by fun_prop)).w587039 fun a p _ v => ?_
  rw [w732419.w528721 _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [w732419.w032618, ← pow_mul]

theorem v750849.v167248 [Primcodable w340002] {e : w262670} (he : w618655 e) (h : v750849 P) :
    ComputablePred fun x : A × ℕ × List w340002 =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (w686899.w536098 he.sat (g := fun x : A × ℕ × List w340002 => ((x.2.1, (φ x.1).v775217), x.2.2))
    (((w686899.v206528 Computable.snd).pair (hφ.comp Computable.fst)).pair (w686899.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (w651995.w626759 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end w823596
