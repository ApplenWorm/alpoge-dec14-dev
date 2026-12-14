import P.M61258

set_option linter.unusedSectionVars false

namespace w823596

open w823596.K MvPolynomial

variable [Primcodable w340002] [w686899.w064767] {R : Type} [CommRing R] [Algebra R w340002] [w717198 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable w340002] [w686899.w064767]

variable (σ) in
noncomputable def w032497 (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem w957194 (l : List ℕ) (k : σ) : w032497 σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [w686899.w064767] [Algebra R w340002] [w717198 R] [Primcodable w340002] in
theorem w388258 (k : σ) : v958399 R σ (Fintype.equivFin σ k) = X k := by simp [v958399]

omit [w686899.w064767] [Algebra R w340002] [w717198 R] [Primcodable w340002] in
theorem w492756 (l : List ℕ) : (l.map (v958399 R σ)).prod = monomial (w032497 σ l) 1 := by
  induction l with
  | nil => rw [show w032497 σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [w388258, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [w957194, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [v958399, dif_neg h, one_mul]
      congr 2
      ext j
      rw [w957194, w957194, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [w686899.w064767] in
theorem w645177 (m : w719490) :
    w455305 R σ m = (m.map fun t => monomial (w032497 σ t.1) (w685942 t.2 : R)).sum := by
  simp only [w455305, w492756, C_mul_monomial, mul_one]

omit [Primcodable w340002] [w686899.w064767] in
theorem w291701 {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (w686899.v563674 (w686899.v753035 hl (h := fun _ b => decide (b = n))
    (w686899.w432057 Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable w340002] [w686899.w064767] in
theorem w083578 {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (w686899.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] w193074 w895075

section
variable {R' : Type} [CommRing R'] [Algebra R' w340002] [w717198 R'] {f : ∀ i, R' →+* Ω i}

theorem w612706 (hf : w193074 e fun (n : ℕ) i (_ : ι → Ω i) => f i (w685942 n)) {m : A → w719490}
    (hm : Computable m) (ht : ∀ k, w193074 e (t k)) :
    w193074 e fun a i x => eval₂ (f i) (fun k => t k a i x) (w455305 R' σ (m a)) :=
  (w193074.v945294 (F := fun y : A × List ℕ × ℕ => fun i x => f i (w685942 y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (w686899.snd .snd)).mul (.w254771 fun k => ((ht k).comp .fst).pow
      (w291701 (w686899.v206528 .snd) _))) hm).v712382 fun a i x => by
    rw [w645177, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, w957194]

theorem w257770 (hf : w193074 e fun (n : ℕ) i (_ : ι → Ω i) => f i (w685942 n))
    {S : A → Finset (MvPolynomial σ R')} (h : w988864 S) (ht : ∀ k, w193074 e (t k)) :
    w895075 e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := w612706 (t := fun k (y : A × w719490) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × w719490 => y.1) .fst
  have h1 := (h0.eq w193074.v665726).w785399 hL
  exact h1.congr fun a i x => by simp [k, w020016]

theorem w230502 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : w193074 e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (w685942 n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : w988864 S) (ht : ∀ j k, w193074 e fun a i x => t a i x j k) :
    w895075 e fun a i x => w619142 (f i) (S a) (t a i x) := by
  have h0 := w257770 hf h fun y : Σ j, d j =>
    (w193074.v910903 (Sum.inr y.1)).mul ((ht y.1 y.2).v182645 Sum.inl)
  exact w895075.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem w570938 : w193074 e fun (n : ℕ) i (_ : ι → Ω i) => e i (w685942 n) := .w220534 w717198.comp

theorem w998385 {e : ∀ i, w340002 →+* Ω i} :
    w193074 e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R w340002)) (w685942 n) :=
  w193074.w220534 (c := fun n => algebraMap R w340002 (w685942 n)) w717198.comp

theorem w536245 {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, w193074 e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    w193074 e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact w193074.v665726.v712382 fun _ _ _ => by simp
  | cons k l ih =>
    refine (w193074.v947633 (w686899.w432057 hn (.const 0)) (ht k) (ih (w686899.v121055 hn (.const 1)))).v712382 fun a i x => ?_
    cases n a <;> simp

theorem w719716 : Function.Surjective (w455305 R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := w717198.surj a
    exact ⟨[([], n)], by simp [w455305]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [w455305]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [w455305, w455305, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, w388258]
    ring

theorem w408884 : Function.Surjective (w020016 R σ) := fun S => by
  obtain ⟨L, hL⟩ := (w719716 (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [w020016, hL]⟩

theorem w513190 (m : w719490) : (w455305 R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R w340002).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (v958399 R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold v958399
      split_ifs <;> simp
  induction m with
  | nil => simp [w455305]
  | cons s m ih =>
    rw [w455305, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem w988864.v011996 : w988864 (w020016 R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem w988864.const (S : Finset (MvPolynomial σ R)) : w988864 fun _ : A => S :=
  let ⟨L, h⟩ := w408884 S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem w988864.comp (h : w988864 S) {g : B → A} (hg : Computable g) : w988864 fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem w193074.w455305 {m : A → w719490} (hm : Computable m) (ht : ∀ k, w193074 e (t k)) :
    w193074 e fun a i x => eval₂ (e i) (fun k => t k a i x) (w823596.w455305 R σ (m a)) :=
  w612706 w570938 hm ht

theorem w193074.v282541 {m : A → w719490} (hm : Computable m) (ht : ∀ k, w193074 e (t k)) (j : σ) :
    w193074 e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (w823596.w455305 R σ (m a))) := by
  classical
  refine (w193074.v945294 (F := fun y : A × List ℕ × ℕ => fun i x => e i (w685942 y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((w570938.comp (w686899.snd .snd)).mul (.v284890 (w291701 (w686899.v206528 .snd) _))).mul
      (.w254771 fun k => ((ht k).comp .fst).pow
      (w686899.v121055 (w291701 (w686899.v206528 .snd) _) (.const _)))) hm).v712382 fun a i x => ?_
  rw [w645177, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, w957194]

theorem w193074.v185148 {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, w193074 e (t k)) : w193074 e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (w193074.w220534 (c := fun _ => c) (.const _)).v712382 fun _ _ _ => by simp
  | add p q h k => exact (h.add k).v712382 fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).v712382 fun _ _ _ => by simp

theorem w193074.w351071 {e : ∀ i, w340002 →+* Ω i} {m : A → w719490} (hm : Computable m) (ht : ∀ k, w193074 e (t k)) :
    w193074 e fun a i x => eval₂ ((e i).comp (algebraMap R w340002)) (fun k => t k a i x) (w823596.w455305 R σ (m a)) :=
  w612706 w998385 hm ht

theorem w895075.v248950 (h : w988864 S) (ht : ∀ k, w193074 e (t k)) :
    w895075 e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  w257770 w570938 h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem w895075.w646542 (h : w988864 S) (ht : ∀ j k, w193074 e fun a i x => t a i x j k) :
    w895075 e fun a i x => w619142 (e i) (S a) (t a i x) :=
  w230502 w570938 h ht

theorem w895075.w199074 {e : ∀ i, w340002 →+* Ω i} (h : w988864 S) (ht : ∀ j k, w193074 e fun a i x => t a i x j k) :
    w895075 e fun a i x => w619142 ((e i).comp (algebraMap R w340002)) (S a) (t a i x) :=
  w230502 w998385 h ht

end

theorem w173782 {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : w719490 × List ℕ =>
    IsWeightedHomogeneous w (w455305 R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (w719490 × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R w340002 (w685942 s.2) else 0).sum :=
    w686899.w408437 (w686899.map (w686899.v206528 .fst) (w686899.v947633 (w686899.w161629 fun k => w686899.w432057 (w291701 (w686899.v206528 .snd) _)
      (w291701 (w686899.v206528 (w686899.snd .fst)) _)) (w717198.comp.comp (w686899.snd .snd)) (.const 0)))
  refine (w686899.w409585 (r := fun (x : w719490 × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R w340002 (w685942 s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (w686899.w377136 (w686899.w432057 h1 (.const 0)).not (w686899.w161629 fun j => w686899.w432057
    (w083578 fun k => w686899.mul (w291701 (w686899.v206528 .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (w686899.v456483 (w686899.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (w455305 R σ m).coeff d =
      (m.map fun s => if w032497 σ s.1 = d then (w685942 s.2 : R) else 0).sum := fun d => by
    rw [w645177, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R w340002 (w685942 s.2) else 0).sum = 0 ↔ (w455305 R σ m).coeff (w032497 σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (w717198.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, w957194]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (w032497 σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, w957194]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, w032497 σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end w823596
