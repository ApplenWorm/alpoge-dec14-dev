module
public import P.M59692
public import P.M21385

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w326263 Pointwise

namespace w099477
variable (S : w192698)

theorem w321208 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.v294081 L}
    {x : Fin (S.r + 1) → L} (h : P.v753664 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.w660725 (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [w473788.v294081.w662836] using this

theorem w251925 (w833363 : w314550) (w577065 : S.G.v415162) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : v178736 σ) {Γ Γ₀ : AddSubgroup (S.G.v294081 S.E)}
    (w603800 : Γ₀.FG) (w157548 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (w307406 : ∀ q, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    w240394 Γ σ o I := by
  classical
  by_cases w713276 : ∃ s₀, v932501 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (w713276 ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := w713276
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (w307406 q h)
  have w938824 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have w915232 : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.v754373 S.homogeneous i
  have hIn : S.ω.w402805 o ξ := ⟨ho, w938824, w915232⟩
  obtain ⟨P₀, hP₀⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous w915232 ⟨o, ho, by rw [w938824]; exact one_ne_zero⟩
  have hspec : ∀ P, v932501 Γ σ o I P → P ∈ S.w213036 P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (w473788.v294081.w486827 (E := S.E) hP₀ h3 w938824 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.v129616 P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have w005232 : S.w785189 {p ∈ S.w213036 P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [w321208 S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, w157548 P h1⟩
    rwa [w321208 S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have w421624 := w833363 S K P₀ w577065 hgen Γ₀ w603800 w005232
  have hstab : ∀ b ∈ S.w885065 P₀, ∀ p ∈ S.w213036 P₀, b + p ∈ S.w213036 P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have w786965 : w473788.v294081.w662836 P₀ σ := (hP₀.w660725 hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.w660725 hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have w994217 := hspec s₀ hs₀
  let H : AddSubgroup (S.G.v294081 S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.w213036 P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using w994217⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (w421624 _ ha.2 _ w994217) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (w421624 _ w994217 _ ha.2) _ w994217
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have w651705 : ∀ P : S.G.v294081 S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [w651705] at h2
    have h2' : P₀.w440010 S.E P := h2
    refine ⟨by simpa [w651705] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (w786965 i)
  · show s₀ + (P - s₀) ∈ S.w213036 P₀
    rw [w651705]
    exact hspec P hP

theorem w502039 (w833363 : w314550) (w577065 : S.G.v415162) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : v178736 σ) {Γ Γ₀ : AddSubgroup (S.G.v294081 S.E)}
    (w603800 : Γ₀.FG) (w157548 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (w307406 : ∀ q, (∀ P x, P ∈ Γ → P.w662836 σ → P.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    w240394 Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine w251925 S w833363 w577065 hσ w603800 w157548 ho w307406 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin S.E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end w099477

theorem w618543 : w099477 := by
  intro w833363 k _ _ r ι ι' ρ hρ ω G hS w144644 w577065 E _ _ _ σ hσ Γ Γ₀ w603800 w157548
  classical
  let S : w192698 :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := w144644, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → w240394 Γ σ o ⊥ := fun o ho =>
    w030947 (fun I _ w307406 => w099477.w502039 S w833363 w577065 hσ w603800 w157548 ho I w307406) ⊥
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
