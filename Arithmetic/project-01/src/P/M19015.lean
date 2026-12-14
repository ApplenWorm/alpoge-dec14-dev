import P.M07364
import P.M02611
import P.M88735

namespace w823596

open w823596.K MvPolynomial

theorem w211147 (M : w870640) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable w340002] [w686899.w064767] {R : Type} [CommRing R] [Algebra R w340002] [w717198 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : w340002 →+* K}

theorem v821721.w228561 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : v821721 ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (w619142 (ε.comp (algebraMap R w340002)) S P ↔ Z P)) :
    w429736 (w020016 R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (w619142 (ε.comp (algebraMap R w340002)) S P ↔ Z P) := by
  refine .v382633 (ComputablePred.to_re ((w895075.decide (ε := ε)
    (P := fun (L : List w719490) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (w619142 (ε.comp (algebraMap R w340002)) (w020016 R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.v817128 (.w318767 fun j => (w895075.v343910 fun k => (⟨j, k⟩ : Σ j, d j)).v560486)
      (.iff (.w199074 .v011996 fun j k => .v910903 _) (w895075.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := w408884 S
  exact ⟨L, k⟩

theorem v821721.v036057 [Fintype κ] {P : (κ → K) → K → Prop}
    (h : v821721 ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : w429736 (w020016 w340002 (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .v382633 ((w895075.decide (ε := ε) (P := fun (L : List w719490) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (w455305 w340002 _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (w455305 w340002 _ m) ≠ 0)
    (.v817128 (w895075.comp h (.const ())) (w895075.w474974 (P := fun (a : List w719490 × w719490) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (w455305 w340002 _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (w455305 w340002 _ a.2) ≠ 0)
      (.v873474 (w193074.eq (.w455305 .snd fun o => by cases o <;> exact .v910903 _) .v665726)
        (.w574912 (w193074.eq (.w455305 .snd fun o => by cases o <;> exact .v910903 _) .v665726).v560486)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [w020016, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, w137746⟩ := w895075.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((w137746 () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (w673099 _ T)
  obtain ⟨L, hL⟩ := w408884 (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft w340002 κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    w950296 ε x z c.f
  have w586492 : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot w586492)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem w603499 [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : w895075 (Ω := fun _ => K) (w588642 ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    w895075 (Ω := fun _ => K) (w588642 ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (w895075.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.v182645 fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable w340002] [w686899.w064767] in
theorem w363679 {Q : w823596.K.v667774 w340002 (Option ι)} (h : v282432 Q) (ε : w340002 →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft w340002 ι s).natDegree, fun x => ?_⟩
    have e := fun y => w950296 ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft w340002 ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft w340002 ι s).map
        (eval₂Hom ε x)).roots.toFinset) fun y hy => Finset.mem_coe.2 (Multiset.mem_toFinset.2
          ((Polynomial.mem_roots z).2 hy))).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · refine ⟨n + m, fun x => ?_⟩
    rw [Nat.cast_add]
    rcases hn x with a | a
    · rcases hm x with b | b
      · exact .inl ((Set.encard_union_le _ _).trans (add_le_add a b))
      · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inr c)) (b.trans le_add_self))
    · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inl c)) (a.trans le_self_add))

theorem w895075.v327114 [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : w895075 (Ω := fun _ => K) (w588642 ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    w895075 (Ω := fun _ => K) (w588642 ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, w570428⟩ := w686899.w196189 (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (w895075.decide (ε := ε) (.v458903 (w603499 (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (w603499 (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).v560486 .snd))) fun a => by
    obtain ⟨Q, -, hQ, w137746⟩ := w895075.lift h
    obtain ⟨n, hn⟩ := w363679 (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => w137746 a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (w603499 h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (w570428 a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem w544717 (l : List w340002) : w429736 id fun b : ℕ => ∀ z ∈ l, z ∈ w199237 b := by
  obtain ⟨S, -, h⟩ := w046291.w604295
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem v821721.v576431 {P : w340002 → Prop} (h : v821721 (RingHom.id w340002) fun x : Unit → w340002 => P (x ()))
    (hf : {y | P y}.Finite) : w429736 id fun b : ℕ => ∀ y, P y → y ∈ w199237 b := by
  obtain ⟨S, h1, h2⟩ := w046291.w402655
  refine .v382633 ((w895075.decide (ε := RingHom.id w340002) (P := fun b (x : Unit → w340002) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.v817128 (w895075.comp h (.const ()))
      (w895075.w474974 (P := fun (a : ℕ × w340002) _ (x : Unit → w340002) => x () = a.2)
        (w193074.eq (.v910903 ()) (w193074.w220534 (c := fun a : ℕ × w340002 => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := w454763.w938724 hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem w808082 (l : List w340002) : w429736 id fun θ : w340002 =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := w046291.w252069 w779189
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .v382633 ((w686899.w912576 (w686899.w409585 (r := fun (θ : w340002) z => z ∈ gen θ)
      (w686899.w536098 (w046291.w796212 w779189) .id) (.const l))
    (w686899.w409585 (r := fun (θ : w340002) w660904 => w660904 = [θ]) (w686899.w432057 (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((w211147 _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := w211147 (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun w660904 hy => ?_⟩⟩
  · rw [hα, w454763.w516886]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => w454763.w516886.1 (m z hz) g hg, rfl⟩)
  · exact (show gen θ = _ from e) ▸ IntermediateField.subset_adjoin _ _ hz
  · obtain ⟨g, hg, rfl⟩ := (h2 _ _ _).1 hy
    have t : θ ∈ IntermediateField.adjoin ℚ {q | q ∈ l} :=
      (show gen θ = _ from e).le (IntermediateField.mem_adjoin_simple_self ℚ θ)
    have : ∀ z ∈ IntermediateField.adjoin ℚ {q | q ∈ l}, g z = z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => exact hg x hx
      | algebraMap x => simp
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
    simp [this θ t]

theorem w376307 {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    w429736 id fun l : List w340002 => ∀ m ∈ S, ∀ d, algebraMap R w340002 (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R w340002 (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem w295701 [Fintype ι] {P : A → (ι → w340002) → Prop}
    (h : w895075 (Ω := fun _ => w340002) (w588642 (RingHom.id w340002)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → w340002, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, w079641⟩ := w686899.w196189
    (r := fun a (l : List w340002) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (w895075.v948321 (ε := RingHom.id w340002) ((h.comp (g := fun a : A × List w340002 => a.1) .fst).subst
      fun j => w193074.w220534 (c := fun a : A × List w340002 => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, w079641⟩

end w823596
