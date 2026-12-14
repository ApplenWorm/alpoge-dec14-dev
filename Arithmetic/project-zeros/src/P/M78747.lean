module
public import P.M55329

@[expose] public section

noncomputable section
namespace w920300.v477383.w103652
open w357961 w357961.w080701

structure w540561 (g : w328301) (I I' : Finset v642603) : Prop where
  w876644 : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : w328301} {I I' : Finset v642603}

theorem w540561.w669187 (h : w540561 g I I') (ω : w131897) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem w540561.w870325 (h : w540561 g I I') (ω : w131897) {n : v642603} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  w741378.1 (h.w876644.1 ω) n hn

theorem w540561.congr (h : w540561 g I I') {ω ω' : w131897} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  w947243.1 (h.w876644.2 ω ω' (w947243.2 hω))

theorem w540561.v660856 (h : w540561 g I I') {ω ω' : w131897} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  w947243.1 (h.w876644.v308409.2 ω ω' (w947243.2 hω))

def w433116 (h : w540561 g I I') (ω : w131897) : Equiv.Perm (w172546 I') where
  toFun x := w886509 I' (g.1 (v569708 I' ω x))
  invFun x := w886509 I' (g.1.symm (v569708 I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', v569708 I' ω (w886509 I' (g.1 (v569708 I' ω x))) n = g.1 (v569708 I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [w288698 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [w475804 _ _ h', h.keep _ n hI, w475804 _ _ h']
    funext m
    have e' := h.v660856 e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (v569708 I' ω (w886509 I' (g.1 (v569708 I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, w288698 _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', v569708 I' ω (w886509 I' (g.1.symm (v569708 I' ω x))) n = g.1.symm (v569708 I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [w288698 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [w475804 _ _ h', h.w669187 _ n hI, w475804 _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (v569708 I' ω (w886509 I' (g.1.symm (v569708 I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, w288698 _ _ m.2]

theorem w540561.w549468 (h : w540561 g I I') (ω : w131897) : w886509 I' (g.1 ω) = w433116 h ω (w886509 I' ω) := by
  show w886509 I' (g.1 ω) = w886509 I' (g.1 (v569708 I' ω (w886509 I' ω)))
  rw [w599090]

theorem w540561.w523517 (h : w540561 g I I') {ω ω' : w131897} (hω : ∀ n ∈ I, ω n = ω' n) : w433116 h ω = w433116 h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', v569708 I' ω x n = v569708 I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [w288698 _ _ h', w288698 _ _ h']
    · rw [w475804 _ _ h', w475804 _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem w540561.w859487 (h : w540561 g I I') (ω : w131897) : g.1 ω = v569708 I' ω (w433116 h ω (w886509 I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [w288698 _ _ h', ← h.w549468]
    rfl
  · rw [w475804 _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.w870325 ω (by simp [hI, h'])

theorem w279507 {Γ : Type} {T : w131897 → Γ} (hT : (w036615.v114596 I).Is T) (hg : w205776 g T = T) :
    ∃ I' : Finset v642603, Disjoint I I' ∧ w540561 g I I' := by
  obtain ⟨S, hS⟩ := (show w663204 g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = w253013 I := w063112.w420725.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (w253013 I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact w947243.1 hf n hn

theorem w540561.conj (hg : w540561 g I I') (hI : Disjoint I I') {e : w328301} {I₂ : Finset v642603} (he : w617952 e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : w540561 (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, w102701, hfix⟩ := he
  have heR := (show w617952 e I' I₂ from ⟨τ, hτ, hinv, w102701, hfix⟩).renaming
  have hE : ∀ (ω : w131897) (n : v642603), e.1 ω n = ω (w066047 τ n) := fun ω n => by
    rw [hτ, ← w063112.w419674 hinv, w063112.w807743]
  have hee : ∀ (ω : w131897) (n : v642603), e.1 ω (w066047 τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : w328301 => f.1 ω n) heR.2
  have hoff : ∀ (ω : w131897) (n : v642603), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => w741378.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', w066047 τ n ∈ I₂ := fun n hn => w102701 ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, w066047 τ n ∈ I' := fun n hn => by
    rw [← w102701] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : w131897, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨w185627 (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have w890199 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : w066047 τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.w870325 _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.w870325  _ (by simp [w890199, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end w920300.v477383.w103652
