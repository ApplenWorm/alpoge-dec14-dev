module
public import P.M78258

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w326263
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {G : ω.w606158} {E : Type} [Field E] [Algebra k E]

def v932501 (Γ : AddSubgroup (G.v294081 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.v294081 E) : Prop :=
  P ∈ Γ ∧ P.w662836 σ ∧ ∃ x, P.v753664 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def w240394 (Γ : AddSubgroup (G.v294081 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.w662836 σ) ∧
    ∀ P, v932501 Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.v294081 E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem w009329 {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (w513829 : w240394 Γ σ o J)
    (h : ∀ P, v932501 Γ σ o I P → v932501 Γ σ o J P) : w240394 Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := w513829
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem w667831 {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (w513829 : w240394 Γ σ o J)
    (hJ' : w240394 Γ σ o J') (h : ∀ P, v932501 Γ σ o I P → v932501 Γ σ o J P ∨ v932501 Γ σ o J' P) : w240394 Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := w513829
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem w588007 : w240394 Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem w794135 (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem w030947 (w424931 : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      w240394 Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : w240394 Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.w662836 σ ∧ P.v753664 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have w513829 : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (w513829 q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine w009329 (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (w513829 q).1 hq P x h1 h2 h3 h4 h5⟩
  have w307406 : ∀ q, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (w513829 q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact w588007
  by_cases hprime : Ideal.IsPrime I
  · exact w424931 I hprime w307406
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine w667831 (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (w794135 I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (w794135 _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (w794135 _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem w251925 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : w802628 p) (w833363 : w883088) [NumberField k] (hρ : v178736 ρ) (G : ω.w606158)
    (hS : ω.v862333) (w144644 : ω.v556251) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : v178736 σ) {Γ : AddSubgroup (G.v294081 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (w307406 : ∀ q, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    w240394 Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases w713276 : ∃ s₀, v932501 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (w713276 ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := w713276
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (w307406 q h)
  have w938824 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have w915232 : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.v754373 hρ i
  have hIn : ω.w402805 o ξ := ⟨ho, w938824, w915232⟩
  have w692779 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.v753664 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have w403134 : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (w307406 q) w403134
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, w911673⟩ := h
    exact ⟨P, h1, x, h3, w911673, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS w144644 hp E K o ξ hIn hadj Γ hΓ w692779
  obtain ⟨P₀, hP₀⟩ := w473788.v294081.w345183 (ω := ω) hρ w915232 ⟨o, ho, by rw [w938824]; exact one_ne_zero⟩
  have w421624 := w833363 k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, v932501 Γ σ o I P → w473788.v294081.w440010 E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (w473788.v294081.w486827 (E := E) hP₀ h3 w938824 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have w786965 : w473788.v294081.w662836 P₀ σ := (hP₀.w660725 hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.w660725 hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have w994217 := hspec s₀ hs₀
  let H : AddSubgroup (G.v294081 E) :=
    { carrier := {b | b ∈ Γ ∧ w473788.v294081.w440010 E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using w994217⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := w421624 _ _ _ ha.2 w994217 hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := w421624 _ _ _ w994217 ha.2 w994217
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have w651705 : ∀ P : G.v294081 E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [w651705] at h2
    refine ⟨by simpa [w651705] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (w786965 i)
  · show w473788.v294081.w440010 E P₀ (s₀ + (P - s₀))
    rw [w651705]
    exact hspec P hP

theorem w502039 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : w802628 p) (w833363 : w883088) [NumberField k] (hρ : v178736 ρ) (G : ω.w606158)
    (hS : ω.v862333) (w144644 : ω.v556251) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : v178736 σ) {Γ : AddSubgroup (G.v294081 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (w307406 : ∀ q, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    w240394 Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine w251925 hC w833363 hρ G hS w144644 hp hσ hΓ ho w307406 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end w326263

theorem w965579 : w326263 := by
  intro p hC w833363 k _ _ r ι ι' ρ hρ ω G hS w144644 hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → w326263.w240394 Γ σ o ⊥ := fun o ho =>
    w326263.w030947 (fun I _ w307406 => w326263.w502039 hC w833363 hρ G hS w144644 hp hσ hΓ ho I w307406) ⊥
  let s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨w294011, w365465⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := w473788.v294081.w940428 hρ (P : ω.v294081 E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨w294011, w365465, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end w387988.w430892
