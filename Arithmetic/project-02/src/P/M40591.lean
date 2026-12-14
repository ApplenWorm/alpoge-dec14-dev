import P.M24687
noncomputable section
namespace w439130.w618655
open scoped Classical

namespace w160567
variable {P : Type} [v074912 P] {V : P → Type}

theorem w059627 (ha : w983855) {I : P → Type} {F : ∀ π, v359570 (V π) → I π → ℝ} (hI : w133511 I)
    (hF : v174850 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : v174850 V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := w620569 hF
  have hc : v037641 (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine v037641.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (v037641.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (w415377 fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (v037641.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (w415377 fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := v037641.v227210 ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (w733139.v754757 .id')) hc
    fun _ => Finset.univ
  have hN' := v037641.v479243 ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := v037641.v227210 ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine w722734 hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have w070244 : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), w070244, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem w203179 (ha : w983855) {I : P → Type} {F : ∀ π, v359570 (V π) → I π → ℝ} (hI : w133511 I)
    (hF : v174850 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : v174850 V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := w047133 ha hI hF fun _ => Finset.univ
  have hG : v174850 (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    w047133 ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (w733139.v754757 .id'))
      (w706003 ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (w415377 fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := w059627 ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact w471473 (w459898 ha hP (w797668 ha hS)) fun π τ =>
    v720834 (F π τ) fun i => w734026 hF ⟨π, i⟩ τ

theorem w047767 (ha : w983855) {f : ∀ π, v359570 (V π) → ℝ} (p : P → Prop)
    (h₁ : v174850 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : v174850 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : v174850 V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := w620569 h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := w620569 h₂
  refine w722734 (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (v037641.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (v037641.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end w160567

open w160567 in
theorem w764604 : w380478 := by
  intro ha
  refine
    { pull := fun h t => w706003 ha h t
      atom := fun hf => w722734 (v037641.v784864 ha hf) (v037641.v784864 ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := w722734 (v037641.v784864 ha ha.zero) (v037641.v784864 ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := w722734 (v037641.v784864 ha ha.one) (v037641.v784864 ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => w459898 ha hf hg
      inv := fun hf => w797668 ha hf
      pow := ?_
      max := fun hf hg => w277453 ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine w471473 (w047133 ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (w133511.fin hn)
      (w706003 ha hf (w733139.v754757 .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI w513829
    refine w047767 ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine w471473 (hI _ Subtype.val (w733139.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine w471473 (w513829 _ Subtype.val (w733139.val .id') fun π => Classical.choose (v541608 _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (v541608 _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (w733139.v754757 .id') Sigma.snd
    exact ⟨w059627 ha hI hF, w203179 ha hI hF, fun s => w047133 ha hI hF s⟩

end w439130.w618655
