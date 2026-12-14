import P.M17949

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open w810138.w954241 (w780342)

theorem w080611 (w606828 : w334258) (aut : w810138.F.w781405) (fr : w021657) : w120049 := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt w321856 w916073 ok O w802905 w538570 w179563 ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, w314287, -, fr⟩ := fr l Y' Λ w916073
  have al : Algebra.IsAlgebraic (v436134 T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (v436134 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[v436134 T] L, ∃ σ : L ≃ₐ[v436134 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have w246276 : ∀ σ : L ≃ₐ[v436134 T] L, ∀ a ∈ w377109 T, σ a ∈ w377109 T := fun σ a => w132351 (σ : L →+* L) (w521144 σ)
  obtain ⟨v, w573381⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[v436134 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ w377109 T, v a ≤ 1 := fun a h => (w573381 a).trans_le ((O.valuation_le_one_iff _).2 (w160371.1 (w246276 σ₂ a h) O w802905 w538570))
  have w687516 : v N₁ = 1 := w780342 v (le _ (natCast_mem _ _)) (le _ (w058158 T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 w314287.ne'), map_one])
  have w397484 := w321856.bas.2
  have w : v (T 0 * w059768 T J) = 1 :=
    (w573381 _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (w176578 T 0) (w713358 (v436134 T) (w176578 T) J)⟩)).trans w179563)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ w377109 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (w246276 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← w573381]; exact e)
  have w798017 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, w747348, k, w583709⟩ := w321856.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (w397484 i)
    exact x.ne (w780342 v x.le (le b w747348) (by rw [w583709, map_pow, w, one_pow]))
  have w809109 := w361913 dt.mod.basis
  obtain ⟨s, hs⟩ := w810138.w292825.w625226 aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := w810138.w557246.w281723 G.j (O.comap (σ₂ : L →+* L))
  have w247127 : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← w559312, hW, w559312, w573381]; rfl
  have w187560 : ∀ a ∈ w377109 T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact w160371.1 (w246276 σ₂ a h) O w802905 w538570
  have w850106 : ∀ a ∈ w377109 T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (w187560 a h)) (not_lt.1 fun c => ((w247127 a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have w569478 : v (ξ I.z) = 1 := w780342 v (le _ (w397484 _)) (le _ (w713358 (w377109 T) w397484 P))
    (hP ▸ w780342 v (le _ (w113124 T 0)) (le _ (w713358 (w377109 T) (w113124 T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, w838305, w862646⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := w213322 w606828 z ok (s := s) (fun i => (hs _).trans (congrArg G.j (w798017 i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ w377109 T := prod_mem fun c _ => w397484 _
    rw [hg, fr _ x1 _ W w838305 (by simpa using w850106 _ (natCast_mem _ N₁) w687516) (fun c => by rw [← w862646 c]; exact w187560 _ (w397484 _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← w862646] using w850106 _ pm (w780342 v (le _ pm) (le _ (w397484 (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, w569478, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, w247127, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (w930654 w397484 (w213857 ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [w798017 i, fU _ a, fU _ a]⟩

variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : v167553 C m} {Λ : w046264 C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : w892023 Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : w377109 T →+* ℂ} {S : Fin m → ℂ}
theorem w948686 (w391106 : w160960) {x v v'} {w : ValuationSubring ℂ} (w097175 : v827334 S X Z T ξ ev N) (ok : G.v364617 I ξ) (hto : G.w186797 I (val ev) x)
    [fd : FiniteDimensional (v436134 T) (G.K T ξ)] (w753680 : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, w418758 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : w902096 I Λ v v' P x S w t) :
    ∃ E : IntermediateField (v436134 T) L, FiniteDimensional (v436134 T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      w688599 T E ev w O → (t → ∃ g, v667774 Λ G.U O g) → v747052 Λ v v' ξ G.U O t := by
  have le := w930654 (w810138.w527224.I.w018520 w097175)
  have hN := fun i => (w097175.hs i).1
  have w668957 : ∀ E O (k : ℕ), w688599 T E ev w O → ∀ a ∈ w455416 ξ, a ∈ E → N ^ k * a ∈ w455416 T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k w456816 a h1 h2 h3 h4 => by
    have := w456816 _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [v939105 ev (pow_mem (natCast_mem _ N) k) (le h1), v855644 ev (natCast_mem _ N), v009364, map_mul, map_pow, w753680,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ w456816 h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := w213857 ok false a
    have b' := w213857 ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := w949102 hN (sub_mem b b')
    have := w668957 _ O k w456816 _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [v701206 ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (v436134 T) L := w097175.basis.isAlgebraic_field
  have v0 : ∀ a ∈ w455416 ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (w273828 _ h).trans (w273828 ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (w213857 ok j a)).trans (hto j a))
    (fun i => (v0 _ (w237514 ξ i)).trans (w097175.w362701 i)) rel
  have w971688 := (s.finite_toSet.biUnion fun a _ => (minpoly (v436134 T) (a : L)).rootSet_finite L).to_subtype
  have w864189 := IntermediateField.finiteDimensional_adjoin (K := v436134 T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (v436134 T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have w566685 : ∀ τ : L ≃ₐ[v436134 T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (v436134 T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (v436134 T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (v436134 T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (v436134 T) (a : L)).rootSet L) = E at w864189 w566685
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO w456816 _ g w227644 => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := w332486 w097175.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.w731930 g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := w097175.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (w227644 P 1).1
  let ψ := (IsLocalRing.residue O).comp ((w455416 T).subtype.codRestrict O fun a => w034976.1 a.2 O hO)
  have eqv : ∀ a b : w455416 T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := w391106 _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (w455416 T) (w455416 T) fun a h => w961592 _ (w521144 τ) h)) ψ w097175.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (w227644 P Q).2 (e ▸ w034976.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.w731930 g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := w949102 hN a.2
  have b : ρ.trans τ a - a ∈ w455416 ξ := sub_mem (w961592 (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (w668957 _ O k w456816 _ b (le_sup_right (a := G.K T ξ) (sub_mem (w566685 _ a ha) (w566685 1 a ha)))
    (e ▸ sub_mem (w961592 (ρ.trans τ : L →+* L) (w521144 _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [w273828 _ (show ρ (N ^ k * a) ∈ w455416 T from w961592 (ρ : L →+* L) (w521144 ρ) hk), w273828 _ hk] at r
  exact (eqv _ _).1 r

end w581521.H.U
