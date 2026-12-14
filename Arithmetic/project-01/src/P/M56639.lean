import P.M89837

namespace w823596.w188379

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'}

theorem w361804 {S : Set K} (hS : S.Countable) :
    ∃ A : Subfield K, (A : Set K).Countable ∧ S ⊆ A ∧ ∀ y, IsAlgebraic A y → y ∈ A := by
  have : Countable (Subfield.closure S) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl))
  refine ⟨(algebraicClosure (Subfield.closure S) K).toSubfield,
    (Algebraic.countable (Subfield.closure S) K).mono fun y hy => mem_algebraicClosure_iff.1 hy,
    fun y hy => (algebraicClosure (Subfield.closure S) K).algebraMap_mem
      ⟨y, Subfield.subset_closure hy⟩,
    fun y hy => mem_algebraicClosure_iff.2 ?_⟩
  exact IsAlgebraic.restrictScalars (S := algebraicClosure (Subfield.closure S) K) _ hy

variable (h : w896417 p O) (h' : w896417 p O')
include h h'

theorem w159513 {k : Type} [Field k] (f : k →+* K) (f' : k →+* K') :
    v818778 O O' f f' ↔ ∀ c, w694117 (f c) (f' c) := by
  constructor
  · exact fun m c => w345950 h h' (by simp) fun n d _ => by simpa using (m.pow n (d * c)).1
  · intro hs
    let _ := f.toAlgebra
    let _ := f'.toAlgebra
    refine ⟨fun c => ?_, fun n c => ?_⟩
    · have := v171196 h h' hs c 1
      rwa [map_one, map_one, map_one, map_one, O.valuation_le_one_iff, O'.valuation_le_one_iff]
        at this
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [eq_comm (a := (1 : K)), eq_comm (a := (1 : K')), map_eq_one_iff _ f.injective,
          map_eq_one_iff _ f'.injective]
      · exact ⟨(hs c).v485831 h h' hn, (hs c).symm.v485831 h' h hn⟩

theorem v343061 (f : ℚ →+* K) (f' : ℚ →+* K') : v818778 O O' f f' := by
  have := h.char
  have := h'.char
  have hz : ∀ z : ℤ, w694117 (z : K) (z : K') := fun z => w345950 h h' (by simp) fun n d hn => by
    simpa using w023801 h h' hn (c := d * z)
  refine (w159513 h h' f f').2 fun c => ?_
  simpa [Rat.cast_def, div_eq_mul_inv] using (hz c.num).mul ((hz c.den).v308409 h h')

theorem v973109 (hr : w280684 O') {k : Type} [Field k]
    [Countable k] {f : k →+* K} {f' : k →+* K'} (hm : v818778 O O' f f') (x : K) :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : Countable k₁) (j : k →+* k₁) (g : k₁ →+* K)
      (g' : k₁ →+* K'), g.comp j = f ∧ g'.comp j = f' ∧ v818778 O O' g g' ∧ x ∈ Set.range g := by
  obtain ⟨A, A1, A2, w800264⟩ := w361804 ((Set.countable_range f).insert x)
  obtain ⟨G, w400965, w979360, G2⟩ := zorn_le_nonempty₀
    {R : Subring (K × K') | ∀ z ∈ R, w694117 z.1 z.2 ∧ z.1 ∈ A}
    (fun c hc ch y hy => ⟨sSup c, fun z hz => by
      obtain ⟨R, hR, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hz
      exact hc hR z hz, fun _ => le_sSup⟩) (f.prod f').range (by
      rintro _ ⟨c, rfl⟩
      exact ⟨(w159513 h h' f f').1 hm c, A2 (Or.inr ⟨c, rfl⟩)⟩)
  have w570428 : ∀ {z}, z ∈ G → z.1 ≠ 0 → z.2 ≠ 0 := fun hz => mt (w979360 _ hz).1.1.2
  let F : Subring (K × K') :=
    { carrier := {z | ∃ a ∈ G, ∃ b ∈ G, b.1 ≠ 0 ∧ z = (a.1 / b.1, a.2 / b.2)}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, w277002, rfl⟩ ⟨c, hc, d, hd, d0, rfl⟩
        exact ⟨_, G.mul_mem ha hc, _, G.mul_mem hb hd, mul_ne_zero w277002 d0,
          Prod.ext (div_mul_div_comm ..) (div_mul_div_comm ..)⟩
      one_mem' := ⟨1, G.one_mem, 1, G.one_mem, one_ne_zero, by simp [Prod.ext_iff]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, w277002, rfl⟩ ⟨c, hc, d, hd, d0, rfl⟩
        exact ⟨_, G.add_mem (G.mul_mem ha hd) (G.mul_mem hb hc), _, G.mul_mem hb hd,
          mul_ne_zero w277002 d0, Prod.ext (div_add_div _ _ w277002 d0) (div_add_div _ _ (w570428 hb w277002) (w570428 hd d0))⟩
      zero_mem' := ⟨0, G.zero_mem, 1, G.one_mem, one_ne_zero, by simp [Prod.ext_iff]⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, w277002, rfl⟩
        exact ⟨_, G.neg_mem ha, b, hb, w277002, Prod.ext (neg_div _ _).symm (neg_div _ _).symm⟩ }
  have hF : F ≤ G := G2 (by
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact ⟨by simpa only [div_eq_mul_inv] using (w979360 a ha).1.mul ((w979360 b hb).1.v308409 h h'),
      A.div_mem (w979360 a ha).2 (w979360 b hb).2⟩) fun z hz => ⟨z, hz, 1, G.one_mem, one_ne_zero, by simp⟩
  have hG : IsField G := ⟨exists_pair_ne _, mul_comm, fun {a} ha => by
    have a1 : a.1.1 ≠ 0 := fun e => ha (Subtype.ext (Prod.ext e ((w979360 _ a.2).1.1.1 e)))
    exact ⟨⟨_, hF ⟨1, G.one_mem, a, a.2, a1, rfl⟩⟩,
      Subtype.ext (Prod.ext (mul_div_cancel₀ _ a1) (mul_div_cancel₀ _ (w570428 a.2 a1)))⟩⟩
  let _ := hG.toField
  let g : G →+* K := (RingHom.fst _ _).comp G.subtype
  let g' : G →+* K' := (RingHom.snd _ _).comp G.subtype
  let φ : G →+* A := g.codRestrict A fun z => (w979360 _ z.2).2
  have : Countable A := A1
  have : Countable G := φ.injective.countable
  let _ := g.toAlgebra
  let _ := g'.toAlgebra
  have hs : ∀ c, w694117 (g c) (g' c) := fun c => (w979360 _ c.2).1
  have key : ∀ (y : K) (y' : K'), y ∈ A → (∀ q : G[X], w694117 (aeval y q) (aeval y' q)) →
      y ∈ Set.range g := fun y y' hy H => by
    have : ((eval₂RingHom g y).prod (eval₂RingHom g' y')).range ≤ G := G2 (by
      rintro _ ⟨q, rfl⟩
      refine ⟨H q, ?_⟩
      show eval₂ g y q ∈ A
      rw [eval₂_eq_sum_range]
      exact sum_mem fun i _ => A.mul_mem (w979360 _ (q.coeff i).2).2 (pow_mem hy i))
      fun z hz => ⟨C ⟨z, hz⟩, Prod.ext (eval₂_C g y) (eval₂_C g' y')⟩
    exact ⟨⟨_, this ⟨X, rfl⟩⟩, eval₂_X g y⟩
  obtain ⟨x', hx⟩ := v537254 (k := G) h h' hs (fun y y' ⟨q, q0, hq⟩ => key y y' (w800264 y
    ⟨q.map φ, Polynomial.map_ne_zero q0, by rw [aeval_def, eval₂_map]; exact hq⟩)) hr x
  exact ⟨G, inferInstance, this, (f.prod f').codRestrict G fun c => w400965 ⟨c, rfl⟩, g, g', rfl, rfl,
    (w159513 h h' g g').2 hs, key x x' (A2 (Or.inl rfl)) hx⟩

end w823596.w188379

namespace w823596

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'}

theorem w853127 (h : w896417 p O) (h' : w896417 p O') (f : ℚ →+* K) (f' : ℚ →+* K') :
    v818778 O O' f f' :=
  w188379.v343061 h h' f f'

theorem w874256 (h : w896417 p O) (h' : w896417 p O') (hr : w280684 O') {k : Type} [Field k]
    [Countable k] {f : k →+* K} {f' : k →+* K'} (hm : v818778 O O' f f') (x : K) :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : Countable k₁) (j : k →+* k₁) (g : k₁ →+* K)
      (g' : k₁ →+* K'), g.comp j = f ∧ g'.comp j = f' ∧ v818778 O O' g g' ∧ x ∈ Set.range g :=
  w188379.v973109 h h' hr hm x

end w823596
