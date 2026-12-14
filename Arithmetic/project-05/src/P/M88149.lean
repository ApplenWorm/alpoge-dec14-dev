module
public import P.M51548

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750 w439130.V.w214750.v126221
open Fintype (card)

namespace w016207

theorem w903527 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem w000244 {σ σ' R : Type} [CommRing R] {e : ℕ} {t : σ → R} {f : σ' → σ}
    (hf : Function.Injective f) (h : w536890 e (t ∘ f)) : w536890 e t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f hf (h'.trans (map_zero _).symm)), w903527 hf hb, ?_⟩
  rw [aeval_rename]
  exact h0

theorem w432233 {σ σ' F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} {t : σ → F} (f : σ' ≃ σ)
    (h : w739731 e r (t ∘ f)) : w739731 e r t := by
  obtain ⟨H, hH, hd, hc, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f f.injective (h'.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans hd, fun α => ?_, ?_⟩
  · have hα : α = Finsupp.mapDomain f (Finsupp.mapDomain f.symm α) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hα, coeff_rename_mapDomain f f.injective]
    exact hc _
  · rw [eval_rename]
    exact h0

theorem w085279 {K K' ι σ : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K']
    {v : ι → K} (w573381 : gen v = ⊤) {x : σ → K'} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (L : IntermediateField ℚ K') (w263956 : ∀ i, algebraMap K K' (v i) ∈ L) (hxL : ∀ i, x i ∈ L) : L = ⊤ := by
  have hK : ∀ f : K, algebraMap K K' f ∈ L := by
    intro f
    have hle : gen v ≤ L.comap (algebraMap K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact w263956 i
    exact hle (w573381 ▸ IntermediateField.mem_top)
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤ L.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact hK f
    · exact hxL i
  exact hle hy

variable (X : w289150) {τ : Type} [Fintype τ] (S : v750023 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [CharZero K']
  [Algebra X.K K'] (x' : S.γ ⊕ τ → K')

def w808120 : X.ι ⊕ τ → K' := Sum.elim (algebraMap X.K K' ∘ X.w) (x' ∘ Sum.inr)

def w381944 (htop : gen (Sum.elim (w297822 X S x') (w808120 X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (w297822 X S x')) (w282623 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (w573381 : ∀ i, ∀ x ∈ gen (w297822 X S x'), D i x = 0)
    (hd : ∀ i j, D i ((w282623 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) : v386368 where
  K := K'
  κ := gen (w297822 X S x')
  w775708 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  fg := by
    refine ⟨(Set.finite_range (Sum.elim (w297822 X S x') (w808120 X S x'))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro y _
    have hle : gen (Sum.elim (w297822 X S x') (w808120 X S x')) ≤
        (IntermediateField.adjoin (gen (w297822 X S x')) (Set.range (Sum.elim (w297822 X S x') (w808120 X S x')))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle (htop ▸ IntermediateField.mem_top)
  s := S.T.card
  T := w282623 X S x' ∘ S.T.equivFin.symm
  basis := hb
  D := D
  vertical := w573381
  dual := hd

def w667821 (htop : gen (Sum.elim (w297822 X S x') (w808120 X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (w297822 X S x')) (w282623 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (w573381 : ∀ i, ∀ x ∈ gen (w297822 X S x'), D i x = 0)
    (hd : ∀ i j, D i ((w282623 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) (z' : v294081 K' ℚ)
    (hloc : v547350 z')
    (hmem : (∀ k, w297822 X S x' k ∈ z'.A) ∧ (∀ l, w808120 X S x' l ∈ z'.A) ∧
      ∀ i, (w282623 X S x' ∘ S.T.equivFin.symm) i ∈ z'.A) : w289150 where
  tov386368 := w381944 X S x' htop hb D w573381 hd
  γ := X.γ ⊕ S.γ
  ι := X.ι ⊕ τ
  c := (w297822 X S x' : X.γ ⊕ S.γ → K')
  w := (w808120 X S x' : X.ι ⊕ τ → K')
  m := S.U.card
  j := fun k => Sum.inr (S.U.equivFin.symm k : S.γ)
  z := z'
  isLocal := hloc
  mem := hmem

omit [CharZero K'] in
theorem w340164 (a : Fin X.m ↪ S.γ)
    (heq : ∀ i ∉ w799342 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (w190533 X S a i) = 0)
    (k : Fin X.m) : x' (.inl (a k)) = algebraMap X.K K' (X.c (X.j k)) := by
  classical
  have hnot : (Sum.inl (a k) : S.γ ⊕ τ) ∉ w799342 X S a := by
    simp only [w799342, Finset.inl_mem_disjSum, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ => ⟨k, rfl⟩
  have hch : ∀ h : ∃ k', a k' = a k, h.choose = k := fun h => a.injective h.choose_spec
  have hex : ∃ k', a k' = a k := ⟨k, rfl⟩
  have h := heq _ hnot
  simp only [w190533, Sum.elim_inl, hex, ↓reduceDIte, hch, map_sub, aeval_X,
    Sum.elim_inr, Function.comp_apply, w289150.y, sub_eq_zero] at h
  exact h

end w016207

open w016207 in
theorem w852928 : w016207 := by
  intro dual indep deriv w947678 X g e τ _ ω S c a K' _ _ _ x' z' hX hτ hS he hT ha hloc w107972 hx' heq hind htop
    w264725 hb
  classical
  set eT := S.T.equivFin
  set w094317 := S.U.equivFin
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have hb' : IsTranscendenceBasis (gen (w297822 X S x')) (w282623 X S x' ∘ eT.symm) := hb.comp_equiv eT.symm
  obtain ⟨D, w675665, w296089⟩ := dual K' (gen (w297822 X S x')) S.T.card _ hb'
  have w578022 : gen (Sum.elim (w297822 X S x') (w808120 X S x')) = ⊤ := by
    refine w085279 hX.top htop _ ?_ ?_
    · rintro (k | l)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl l), rfl⟩
    · rintro (j | t)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr j), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inr t), rfl⟩
  have w439459 : ∀ p : S.T, w282623 X S x' p ∈ z'.A ∧ z'.val (w282623 X S x' p) = t₀ p := by
    rintro ⟨i | t, hi⟩
    · exact w107972 _ (X.mem.2.2 i)
    · exact hx' (.inr t)
  have hmem : (∀ k, w297822 X S x' k ∈ z'.A) ∧ (∀ l, w808120 X S x' l ∈ z'.A) ∧
      ∀ i, (w282623 X S x' ∘ eT.symm) i ∈ z'.A := by
    refine ⟨?_, ?_, fun i => (w439459 _).1⟩
    · rintro (k | j)
      · exact (w107972 _ (X.mem.1 k)).1
      · exact (hx' (.inl j)).1
    · rintro (l | t)
      · exact (w107972 _ (X.mem.2.1 l)).1
      · exact (hx' (.inr t)).1
  set X' := w667821 X S x' w578022 hb' D w675665 w296089 z' hloc hmem
  have hfix := w340164 X S x' a heq
  let w679729 : Fin X.m ⊕ Fin X.s → Fin X'.m ⊕ Fin X'.s :=
    Sum.map (fun k => w094317 ⟨a k, (ha k).1⟩) fun i => eT ⟨.inl i, hT i⟩
  have w925119 : Function.Injective w679729 := by
    exact Sum.map_injective.2 ⟨fun k k' h => a.injective (congrArg Subtype.val (w094317.injective h)),
      fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
  have w315501 : ∀ t, X'.y (w679729 t) = algebraMap X.K K' (X.y t) := by
    rintro (k | i)
    · show x' (.inl (w094317.symm (w094317 ⟨a k, (ha k).1⟩) : S.γ)) = _
      rw [Equiv.symm_apply_apply]
      exact hfix k
    · show w282623 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have hsize : ∀ g₀ x, w854558 g₀ X.y x → w854558 g₀ X'.y (algebraMap X.K K' x) :=
    fun g₀ x h => w947678 g₀ g₀ _ _ X.K K' (algebraMap X.K K') w679729 X.y X'.y x w925119 w315501 le_rfl h
  have hconst : ∀ x ∈ X.κ, algebraMap X.K K' x ∈ gen (w297822 X S x') := by
    intro x hx
    rw [hX.base] at hx
    have hle : gen X.c ≤ (gen (w297822 X S x')).comap (algebraMap X.K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨.inl k, rfl⟩
    exact hle hx
  let ε : w289150.v938478 X X' :=
    { j := algebraMap X.K K'
      e := ⟨fun i => eT ⟨.inl i, hT i⟩, fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
      coord := fun i => by
        show w282623 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      const := hconst
      size := hsize
      val := w107972 }
  refine ⟨X', ε, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inr, fun t => (hx' (.inr t)).2, fun u hu hj hw => deriv X.K K' (S.γ ⊕ τ) x' htop u hj ?_⟩
    rintro (j | t)
    · exact hu (x' (.inl j)) (IntermediateField.subset_adjoin ℚ (Set.range (w297822 X S x')) ⟨.inr j, rfl⟩)
    · exact hw t
  · have hy : X'.y = w263211 X S x' ∘ Sum.map w094317.symm eT.symm := by
      funext t
      rcases t with k | i <;> rfl
    have w536946 : ∀ x, w854558 g X.y x → w854558 e X'.y (algebraMap X.K K' x) := fun x h =>
      w947678 g e _ _ K' K' (RingHom.id K') id X'.y X'.y _ Function.injective_id (fun _ => rfl) (by omega)
        (hsize g x h)
    have hnew : ∀ l, w854558 e X'.y (x' l) := fun l =>
      w947678 e e _ _ K' K' (RingHom.id K') (Sum.map w094317 eT) (w263211 X S x') X'.y (x' l)
        (Sum.map_injective.2 ⟨w094317.injective, eT.injective⟩) (by rintro (j | p) <;> simp [hy]) le_rfl (w264725 l)
    refine ⟨?_, rfl, w578022, ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact (indep X g τ S a K' x' hX hT (fun k => (ha k).1) heq hind).comp _
        (Sum.map_injective.2 ⟨w094317.symm.injective, eT.symm.injective⟩)
    · have h1 := hX.card_le
      have h2 := hS.1
      have h3 : S.U.card ≤ card S.γ := Finset.card_le_univ _
      have h4 : S.T.card ≤ X.s + card τ := by simpa using Finset.card_le_univ S.T
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      show card (Fin S.U.card ⊕ Fin S.T.card) + card (X.γ ⊕ S.γ) + card (X.ι ⊕ τ) + S.T.card ≤ e
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (k | j)
      · exact w536946 _ (hX.size.1 k)
      · exact hnew (.inl j)
    · rintro (l | t)
      · exact w536946 _ (hX.size.2.1 l)
      · exact hnew (.inr t)
    · intro i
      refine (?_ : ∀ p : S.T, @w854558 e _ K' _ X'.y (w282623 X S x' p)) (eT.symm i)
      rintro ⟨i₀ | t, hp⟩
      · exact w536946 _ (hX.size.2.2 i₀)
      · exact hnew (.inr t)
  · rintro (k | j)
    · exact .inl ⟨k, (w107972 _ (X.mem.1 k)).2⟩
    · exact .inr ⟨j, (hx' (.inl j)).2⟩
  · intro h J w029736 hω
    refine ⟨?_, fun i => ?_⟩
    · rintro (l | t)
      · show ht (z'.val (algebraMap X.K K' (X.w l))) ≤ _
        rw [(w107972 _ (X.mem.2.1 l)).2]
        exact w029736.1 l
      · show ht (z'.val (x' (.inr t))) ≤ _
        rw [(hx' (.inr t)).2]
        exact hω t
    · show ht (z'.val (w282623 X S x' (eT.symm i))) ≤ _
      rw [(w439459 _).2]
      generalize eT.symm i = p
      rcases p with ⟨i₀ | t, hp⟩
      · exact w029736.2 i₀
      · exact hω t
  · intro e' r w358325
    have hy : z'.val ∘ X'.y = S.v456095 c t₀ ∘ Sum.map w094317.symm eT.symm := by
      funext t
      rcases t with k | i
      · exact (hx' (.inl _)).2
      · exact (w439459 _).2
    have hT' : z'.val ∘ X'.T = (fun p : S.T => t₀ p) ∘ eT.symm := funext fun i => (w439459 _).2
    rcases w358325 with h | h
    · exact .inl (w000244 (Sum.map_injective.2 ⟨w094317.symm.injective, eT.symm.injective⟩)
        (by rw [← hy]; exact h))
    · exact .inr (w432233 eT.symm (by rw [← hT']; exact h))

end w439130.v262029.w374723.w838338
