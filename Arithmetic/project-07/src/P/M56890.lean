module

public import P.M38282

@[expose] public section

noncomputable section
namespace w387988.w897473

namespace w421538

open IntermediateField

section Disjoint

variable {k K L E : Type} [Field k] [Field K] [Field L] [Field E] [Algebra k K] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E]

private def w993968 (y : K →ₐ[k] E) (G : IntermediateField k L) : Set E :=
  {a | ∃ g ∈ G, ∃ f : K, a = algebraMap L E g * y f}

omit [IsScalarTower k L E] in
private lemma w924413 {y : K →ₐ[k] E} {G : IntermediateField k L} {a b : E} (ha : a ∈ w993968 y G)
    (hb : b ∈ w993968 y G) : a * b ∈ w993968 y G := by
  obtain ⟨g, hg, f, rfl⟩ := ha
  obtain ⟨g', hg', f', rfl⟩ := hb
  exact ⟨g * g', G.mul_mem hg hg', f * f', by rw [map_mul, map_mul]; ring⟩

omit [IsScalarTower k L E] in
private lemma w438820 {y : K →ₐ[k] E} {G : IntermediateField k L} {a b : E}
    (ha : a ∈ Submodule.span k (w993968 y G)) (hb : b ∈ Submodule.span k (w993968 y G)) :
    a * b ∈ Submodule.span k (w993968 y G) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact w924413 ha hb

omit [IsScalarTower k L E] in
private lemma w923875 (y : K →ₐ[k] E) (G : IntermediateField k L) :
    Algebra.adjoin k (Set.range y ∪ algebraMap L E '' G) ≤
      (Submodule.span k (w993968 y G)).toSubalgebra
        (Submodule.subset_span ⟨1, G.one_mem, 1, by simp⟩) (fun _ _ => w438820) := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨f, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact Submodule.subset_span ⟨1, G.one_mem, f, by simp⟩
  · exact Submodule.subset_span ⟨g, hg, 1, by simp⟩

private def w011663 {β : Type} (y : K →ₐ[k] E) (G : IntermediateField k L) (B : Module.Basis β k K) (a : E) :
    Prop :=
  ∃ h : β →₀ L, (∀ b, h b ∈ G) ∧ a = h.sum fun b c => algebraMap L E c * y (B b)

private lemma w778134 {β : Type} {y : K →ₐ[k] E} {G : IntermediateField k L} (B : Module.Basis β k K)
    {a : E} (ha : a ∈ Submodule.span k (w993968 y G)) : w011663 y G B a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, f, rfl⟩ := ha
    refine ⟨(B.repr f).mapRange (fun c => algebraMap k L c * g) (by simp), fun b => ?_, ?_⟩
    · simpa using G.mul_mem (G.algebraMap_mem (B.repr f b)) hg
    · rw [Finsupp.sum_mapRange_index (by simp)]
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun b _ => ?_
      rw [map_smul, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
      ring
  | zero => exact ⟨0, fun b => by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h, hh, rfl⟩ := ha
    obtain ⟨h', hh', rfl⟩ := hb
    refine ⟨h + h', fun b => by simpa using G.add_mem (hh b) (hh' b), ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [map_add, add_mul])]
  | smul c a _ ha =>
    obtain ⟨h, hh, rfl⟩ := ha
    refine ⟨algebraMap k L c • h, fun b => by simpa using G.smul_mem (x := c) (hh b), ?_⟩
    rw [Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
    ring

omit [Algebra k L] [IsScalarTower k L E] in
private lemma v821012 {β : Type} {y : K →ₐ[k] E}
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (B : Module.Basis β k K) (s : Finset β) (c : β → L)
    (hc : ∑ b ∈ s, algebraMap L E (c b) * y (B b) = 0) : ∀ b ∈ s, c b = 0 := by
  classical
  let e := s.equivFin.symm
  have hli := hy _ (fun t => B (e t)) (B.linearIndependent.comp _ (Subtype.val_injective.comp e.injective))
  rw [Fintype.linearIndependent_iff] at hli
  have w579418 := hli (fun t => c (e t)) (by
    calc ∑ t, c (e t) • (y ∘ fun t => B (e t)) t
        = ∑ t, (fun b : s => algebraMap L E (c b) * y (B b)) (e t) := by simp [Algebra.smul_def]
      _ = ∑ b : s, algebraMap L E (c b) * y (B b) := e.sum_comp (fun b : s => algebraMap L E (c b) * y (B b))
      _ = 0 := by rw [Finset.sum_coe_sort s (fun b => algebraMap L E (c b) * y (B b))]; exact hc)
  intro b hb
  simpa using w579418 (e.symm ⟨b, hb⟩)

omit [IsScalarTower k L E] in
private lemma w320013 {β : Type} {y : K →ₐ[k] E}
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (B : Module.Basis β k K) (G : IntermediateField k L) {n : ℕ} (v : Fin n → L) (w573381 : LinearIndependent G v)
    (a : Fin n → E) (ha : ∀ j, w011663 y G B (a j)) (hsum : ∑ j, a j * algebraMap L E (v j) = 0) :
    ∀ j, a j = 0 := by
  classical
  choose h hh ha using ha
  let s := Finset.univ.biUnion fun j => (h j).support
  have hs : ∀ j, (h j).support ⊆ s := fun j =>
    Finset.subset_biUnion_of_mem (fun j => (h j).support) (Finset.mem_univ j)
  have w354342 : ∀ j, a j = ∑ b ∈ s, algebraMap L E (h j b) * y (B b) := fun j => by
    rw [ha j, Finsupp.sum_of_support_subset _ (hs j) _ (fun b _ => by simp)]
  have w579418 : ∀ b ∈ s, ∑ j, h j b * v j = 0 := by
    refine v821012 hy B s _ ?_
    calc ∑ b ∈ s, algebraMap L E (∑ j, h j b * v j) * y (B b)
        = ∑ b ∈ s, ∑ j, algebraMap L E (h j b) * y (B b) * algebraMap L E (v j) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]
          ring
      _ = ∑ j, a j * algebraMap L E (v j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [w354342 j, Finset.sum_mul]
      _ = 0 := hsum
  have w639332 : ∀ b j, h j b = 0 := by
    intro b j
    by_cases hb : b ∈ s
    · have := Fintype.linearIndependent_iff.1 w573381 (fun j => ⟨h j b, hh j b⟩)
        (by simpa [IntermediateField.smul_def] using w579418 b hb) j
      simpa using congrArg Subtype.val this
    · exact Finsupp.notMem_support_iff.1 fun hm => hb (hs j hm)
  intro j
  rw [w354342 j]
  simp [w639332]

private lemma w023193 {y : K →ₐ[k] E}
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f))
    (G : IntermediateField k L) (F : IntermediateField k E) (hF : F ≤ adjoin k (Set.range y ∪ algebraMap L E '' G))
    {n : ℕ} (v : Fin n → L) (w573381 : LinearIndependent G v) : LinearIndependent F (algebraMap L E ∘ v) := by
  classical
  set A := Algebra.adjoin k (Set.range y ∪ algebraMap L E '' G)
  have hden : ∀ c ∈ F, ∃ s ∈ A, s ≠ 0 ∧ c * s ∈ A := by
    intro c hc
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 (hF hc)
    by_cases h0 : s = 0
    · exact ⟨1, A.one_mem, one_ne_zero, by simp [h0, A.zero_mem]⟩
    · exact ⟨s, hs, h0, by rwa [div_mul_cancel₀ r h0]⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  choose s hsA hs0 hgs using fun j => hden (g j) (g j).2
  have w728137 : ∏ l, s l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs0 l
  have hmem : ∀ j, (g j : E) * ∏ l, s l ∈ A := fun j => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
    exact A.mul_mem (hgs j) (A.prod_mem fun l _ => hsA l)
  have hg' : ∑ j, (g j : E) * algebraMap L E (v j) = 0 := by
    simpa [IntermediateField.smul_def] using hg
  have w579418 := w320013 hy (Module.Basis.ofVectorSpace k K) G v w573381 (fun j => (g j : E) * ∏ l, s l)
    (fun j => w778134 _ (w923875 y G (hmem j))) (by
      simp_rw [mul_right_comm _ (∏ l, s l)]
      rw [← Finset.sum_mul, hg', zero_mul])
  exact_mod_cast (mul_eq_zero.1 (w579418 j)).resolve_right w728137

omit [Algebra k L] [IsScalarTower k L E] in
private lemma w087504 {F : IntermediateField k E}
    (hF : ∀ c ∈ F, c ∈ Set.range (algebraMap L E)) {n : ℕ} {w : Fin n → E} (hw : LinearIndependent L w) :
    LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg j
  choose l hl using fun j => hF _ (g j).2
  have w579418 := hw l (by simpa [Algebra.smul_def, hl, IntermediateField.smul_def] using hg)
  exact Subtype.ext (by rw [← hl j, w579418 j, map_zero]; rfl)

end Disjoint

section Power

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

private def w963366 (D : Derivation k K K) [DecidableEq PEmpty] : v499093 D PEmpty where
  L := k
  x := fun i => i.elim
  independent := fun i => i.elim
  adjoin_eq := eq_top_iff.2 fun c _ => (adjoin k _).algebraMap_mem c
  pd := fun i => i.elim
  w981607 := fun i => i.elim

private def w862877 {D : Derivation k K K} {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (P : v499093 D α) : v499093 D β where
  L := P.L
  x b := P.x (e.symm b)
  independent b n f hf := by
    have w181343 : (⋃ j ∈ ({b}ᶜ : Set β), Set.range (P.x (e.symm j))) =
        ⋃ j ∈ ({e.symm b}ᶜ : Set α), Set.range (P.x j) := by
      ext c
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range, exists_prop]
      constructor
      · rintro ⟨j, hj, g, rfl⟩
        exact ⟨e.symm j, fun h => hj (e.symm.injective h), g, rfl⟩
      · rintro ⟨j, hj, g, rfl⟩
        exact ⟨e j, fun h => hj (by rw [← h, Equiv.symm_apply_apply]), g, by simp⟩
    rw [w181343]
    exact P.independent (e.symm b) n f hf
  adjoin_eq := by
    rw [e.symm.surjective.iUnion_comp (fun j => Set.range (P.x j))]
    exact P.adjoin_eq
  pd b := P.pd (e.symm b)
  w981607 i j f := by
    rw [P.w981607]
    by_cases h : i = j <;> simp [h]

private theorem w092380 (hE : w922596) (hK : w030724 k K) (D : Derivation k K K) {α : Type}
    [DecidableEq α] [DecidableEq (Option α)] (P : v499093 D α) : Nonempty (v499093 D (Option α)) := by
  obtain ⟨E, w864189, w712124, w923451, w735378, y, -, hadj, w745081, w197245⟩ := hE k K P.L hK
  choose w656220 w264632 w546381 using w197245
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap P.L E).injective
  let φ := IsScalarTower.toAlgHom k P.L E
  let x : Option α → K →ₐ[k] E := fun o => o.elim y fun j => φ.comp (P.x j)
  let pd : Option α → Derivation k E E := fun o => o.elim (w656220 0 D) fun i => w656220 (P.pd i) 0
  have hind : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
      LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set (Option α)), Set.range (x j))) (x i ∘ f) := by
    rintro (_ | i) n f hf
    · have hle : adjoin k (⋃ j ∈ ({none}ᶜ : Set (Option α)), Set.range (x j)) ≤ φ.fieldRange := by
        rw [adjoin_le_iff]
        intro c hc
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range] at hc
        obtain ⟨j, hj, g, rfl⟩ := hc
        cases j with
        | none => exact absurd rfl hj
        | some j => exact ⟨P.x j g, rfl⟩
      refine w087504 (fun c hc => ?_) (w745081 n f hf)
      obtain ⟨c', rfl⟩ := hle hc
      exact ⟨c', rfl⟩
    · refine w023193 w745081 (adjoin k (⋃ j ∈ ({i}ᶜ : Set α), Set.range (P.x j))) _ ?_
        (P.x i ∘ f) (P.independent i n f hf)
      rw [adjoin_le_iff]
      intro c hc
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range] at hc
      obtain ⟨j, hj, g, rfl⟩ := hc
      refine subset_adjoin _ _ ?_
      cases j with
      | none => exact Or.inl ⟨g, rfl⟩
      | some j =>
        refine Or.inr ⟨P.x j g, subset_adjoin _ _ ?_, rfl⟩
        exact Set.mem_biUnion (fun h : j = i => hj (by rw [h])) ⟨g, rfl⟩
  have w480402 : adjoin k (⋃ j, Set.range (x j)) = ⊤ := by
    have hL : ∀ c : P.L, algebraMap P.L E c ∈ adjoin k (⋃ j, Set.range (x j)) := by
      have hle : (adjoin k (⋃ j, Set.range (P.x j))).map φ ≤ adjoin k (⋃ j, Set.range (x j)) := by
        rw [adjoin_map, adjoin_le_iff]
        rintro _ ⟨c, hc, rfl⟩
        obtain ⟨j, g, rfl⟩ := Set.mem_iUnion.1 hc
        exact subset_adjoin _ _ (Set.mem_iUnion.2 ⟨some j, g, rfl⟩)
      intro c
      refine hle ?_
      rw [P.adjoin_eq]
      exact ⟨c, trivial, rfl⟩
    have hle : adjoin P.L (Set.range y) ≤
        (adjoin k (⋃ j, Set.range (x j))).toSubfield.toIntermediateField hL := by
      rw [adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      show y g ∈ adjoin k (⋃ j, Set.range (x j))
      exact subset_adjoin _ _ (Set.mem_iUnion.2 ⟨none, g, rfl⟩)
    rw [hadj] at hle
    exact eq_top_iff.2 fun c _ => hle (mem_top : c ∈ (⊤ : IntermediateField P.L E))
  have hpd : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0 := by
    rintro (_ | i) (_ | j) f
    · show w656220 0 D (y f) = _
      rw [w546381]
      simp [x]
    · show w656220 0 D (φ (P.x j f)) = _
      rw [IsScalarTower.toAlgHom_apply, w264632]
      simp
    · show w656220 (P.pd i) 0 (y f) = _
      rw [w546381]
      simp
    · show w656220 (P.pd i) 0 (φ (P.x j f)) = if some i = some j then φ (P.x i (D f)) else 0
      rw [IsScalarTower.toAlgHom_apply, w264632, P.w981607]
      by_cases h : i = j <;> simp [h, φ]
  exact ⟨{ L := E, x := x, independent := hind, adjoin_eq := w480402, pd := pd, w981607 := hpd }⟩

end Power

end w421538

open w421538 in
theorem w635129 : w421538 := by
  intro hE k K _ _ _ _ hK D ι _ inst
  have key : ∀ (α : Type) [Fintype α], ∀ _ : DecidableEq α, Nonempty (v499093 D α) := by
    classical
    refine Fintype.induction_empty_option (P := fun α _ => ∀ _ : DecidableEq α, Nonempty (v499093 D α)) ?_ ?_ ?_
    · intro α β _ e h _
      exact ⟨w862877 e (h _).some⟩
    · intro _
      exact ⟨w963366 D⟩
    · intro α _ h _
      exact w092380 hE hK D (h _).some
  exact key ι inst

end w387988.w897473
