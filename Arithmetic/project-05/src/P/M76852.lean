import P.M06603

noncomputable section
namespace w439130.v861911
open NumberField Height MvPolynomial Module w313156

private def split {τ : Type} [DecidableEq τ] (D : Finset τ) : {s // s ∉ D} ⊕ D ≃ τ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun l := if h : l ∈ D then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  left_inv := by rintro (⟨l, h⟩ | ⟨l, h⟩) <;> simp [h]
  right_inv l := by by_cases h : l ∈ D <;> simp [h]

private lemma w509001 {ι ι' M : Type} [AddCommMonoid M] (f : ι → ι') (w : ι' → M) (u : ι →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, add_smul]

private lemma w723486 {ι ι' B : Type} [DecidableEq B] {β : ι → B} {β' : ι' → B} {n : ℕ} {f : ι → ι'}
    (hf : Function.Injective f) (hβ : ∀ l, β' (f l) = β l) {P : MvPolynomial ι ℤ} (hP : v721114 β n P) :
    v721114 β' n (rename f P) := by
  classical
  obtain ⟨⟨k, hk⟩, w795580, hc⟩ := hP
  refine ⟨⟨k, fun {d} hd => ?_⟩, ?_, fun α => ?_⟩
  · rw [← MvPolynomial.mem_support_iff, support_rename_of_injective hf, Finset.mem_image] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    rw [w509001]
    convert hk (MvPolynomial.mem_support_iff.mp hu) using 3
    funext l
    simp [hβ]
  · exact (totalDegree_rename_le f P).trans w795580
  · by_cases hα : α ∈ (rename f P).support
    · rw [support_rename_of_injective hf, Finset.mem_image] at hα
      obtain ⟨u, -, rfl⟩ := hα
      rw [coeff_rename_mapDomain f hf]
      exact hc u
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp

section Transport
variable {τ ι F : Type} [Field F]

private lemma w851258 (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) (l : ι) :
    aeval (x ∘ g) (pderiv l (rename g.symm P)) = aeval x (pderiv (g l) P) := by
  conv_lhs => rw [← g.symm_apply_apply l]
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [pderiv_rename g.symm.injective, aeval_rename, hx]

private lemma w507569 (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) :
    aeval (x ∘ g) (rename g.symm P) = aeval x P := by
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [aeval_rename, hx]

private lemma w328988 {σ : Type} [Fintype σ] [DecidableEq σ] (g : ι → τ) (Λ : Set τ) (x : τ → F)
    (w : σ → τ → F) (I J : σ → ι) :
    w544777 (g ⁻¹' Λ) (x ∘ g) (fun s => w s ∘ g) I J = w544777 Λ x w (g ∘ I) (g ∘ J) := rfl

variable [NumberField F]

private lemma w465209 {B : Type} (g : ι ≃ τ) (β : τ → B) (x : τ → F) (b : B) :
    w485692 (β ∘ g) (x ∘ g) b = w485692 β x b := by
  unfold w485692
  exact logHeight_comp_equiv (g.subtypeEquiv fun _ => Iff.rfl) (fun l : {l // β l = b} => x l)

private lemma w735154 {B : Type} (g : ι ≃ τ) (β : τ → B) (Λ : Set τ) (x : τ → F) :
    w743146 (β ∘ g) (g ⁻¹' Λ) (x ∘ g) = w743146 β Λ x := by
  unfold w743146
  congr! 3 with w
  constructor
  · rintro ⟨l, hl, l', h1, h2⟩
    exact ⟨g l, hl, g l', h1, h2⟩
  · rintro ⟨l, hl, l', h1, h2⟩
    refine ⟨g.symm l, by simpa using hl, g.symm l', by simpa using h1, by simpa using h2⟩

end Transport

theorem w248242 : w387395 := by
  intro w045661 𝒟 e B C hG τ F _ _ _ _ β x n S v Λ w573381 hp hcard w795580 hΛ
  let g := split S.D
  have hG' := hG n {s // s ∉ S.D} S.D Bool (β ∘ g) (fun i => rename g.symm (S.R i.1)) (g ⁻¹' Λ)
    (hp.imp_right fun h => by simp [h]) (by rw [Fintype.card_congr g]; exact hcard)
    (fun i => w723486 g.symm.injective (fun l => by simp) (S.small i.1 i.2)) F (x ∘ g)
    (fun s => v s.1 ∘ g) w795580 (fun l hl => hΛ _ hl) (fun i => by rw [w507569]; exact S.zero i.1 i.2)
    (by
      convert S.jacobian using 2
      funext i j
      exact w851258 g x _ _)
    (fun s t => by
      have := (w573381 s.1 s.2).1 t.1 t.2
      simpa [g, split, Subtype.ext_iff] using this)
    (fun s i => by
      simp only [Function.comp_apply, w851258]
      exact (Equiv.sum_comp g (fun l => v s.1 l * aeval x (pderiv l (S.R i.1)))).trans ((w573381 s.1 s.2).2 i.1 i.2))
  rcases hG' with ⟨H, w152520, hHs, w708344⟩ | hle
  · refine Or.inl ⟨rename Subtype.val H, fun h => w152520 (rename_injective _ Subtype.val_injective (by simpa using h)),
      w723486 Subtype.val_injective (fun _ => rfl) hHs, fun l hl => ?_, by rw [aeval_rename]; exact w708344⟩
    obtain ⟨s, -, rfl⟩ := mem_vars_rename _ _ hl
    exact s.2
  · refine Or.inr ?_
    let E : {p : ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) × ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) //
        (β ∘ g) ∘ p.1 = (β ∘ g) ∘ .inl ∧ (β ∘ g) ∘ p.2 = (β ∘ g) ∘ .inl} ≃
        {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) // β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} :=
      ((Equiv.arrowCongr (.refl _) g).prodCongr (Equiv.arrowCongr (.refl _) g)).subtypeEquiv fun _ => Iff.rfl
    have w559697 : ∑ s, w485692 (β ∘ g) (x ∘ g) ((β ∘ g) (.inl s)) =
        ∑ s : {s // s ∉ S.D}, w485692 β x (β s.1) :=
      Finset.sum_congr rfl fun s _ => w465209 g β x _
    have w264725 : ∑ b, w485692 (β ∘ g) (x ∘ g) b = ∑ b, w485692 β x b :=
      Finset.sum_congr rfl fun b _ => w465209 g β x b
    rw [w559697, w264725, w735154] at hle
    rw [← logHeight_comp_equiv E]
    exact hle

end w439130.v861911
