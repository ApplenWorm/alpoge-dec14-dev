import P.M51877
import P.M50410
import P.M03163

noncomputable section

namespace w439130.w893729.v240138

open Module w902588 w848704 w285463 Scheme IsLocalRing Polynomial
open scoped Classical

theorem v417229 {E : Type} [Field E] [IsAlgClosed E] (Q : ValuationSubring E) : IsAlgClosed (ResidueField Q) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨q, rfl, h1, h2⟩ := lifts_and_degree_eq_and_monic ((mem_lifts _).2 (map_surjective _ residue_surjective p)) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective E (IsFractionRing.injective Q E) q
    (h1 ▸ (degree_pos_of_irreducible hi).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral Q x from ⟨q, h2, hx⟩)
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective Q E)] at hx
  exact ⟨residue Q y, by rw [eval_map, eval₂_at_apply, show q.eval y = 0 from hx, map_zero]⟩

theorem v779970 (κ A Ω : Type) [Field κ] [CommRing A] [Nontrivial A] [Field Ω] [IsAlgClosed Ω] [Algebra κ A] [Algebra κ Ω]
    [Algebra.FiniteType κ A] : Nonempty (A →ₐ[κ] Ω) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have : Module.Finite κ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  exact ⟨(IsAlgClosed.lift (S := A ⧸ m)).comp (Ideal.Quotient.mkₐ _ m)⟩

theorem w156835 {O k Ω : Type} [CommRing O] [IsLocalRing O] [Field k] [Field Ω] [IsAlgClosed Ω] (ρ : O →+* k)
    (τ : O →+* Ω) [IsLocalHom ρ] [IsLocalHom τ] (S : Finset k) : ∃ (A : Subring k) (φ : A →+* Ω),
      (∀ a, ∃ h, φ ⟨ρ a, h⟩ = τ a) ∧ ∀ x ∈ S, ∃ h, x ≠ 0 → φ ⟨x, h⟩ ≠ 0 := by
  let _ := (ResidueField.lift ρ).toAlgebra
  let _ := (ResidueField.lift τ).toAlgebra
  let A := Algebra.adjoin (ResidueField O) ((S ∪ S.image (·⁻¹) : Finset k) : Set k)
  have : Algebra.FiniteType (ResidueField O) A := (Subalgebra.fg_iff_finiteType _).1 ⟨_, rfl⟩
  obtain ⟨φ⟩ := v779970 (ResidueField O) A Ω
  refine ⟨A.toSubring, φ, fun a => ⟨A.algebraMap_mem (residue O a), φ.commutes (residue O a)⟩, fun x hx =>
    ⟨Algebra.subset_adjoin (Finset.mem_union_left _ hx), fun h => ?_⟩⟩
  have h1 : x⁻¹ ∈ A := Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  exact left_ne_zero_of_mul_eq_one ((map_mul φ _ ⟨_, h1⟩).symm.trans
    ((congrArg φ (Subtype.ext (mul_inv_cancel₀ h))).trans (map_one φ)))

theorem v255836 (hK : w123865) (hL : w325526) (hC : Core) {F K₀ : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀]
    (hF : w199692 F K₀) {O : ValuationSubring F} (hO : O ≠ ⊤) {d : Derivation F K₀ K₀} {t : K₀} (ht : d t = 1)
    {n : ℕ} {B : Fin n → Subalgebra O K₀} {θ δ} (hB : v776336 O d B θ δ) : ∃ (N : ℕ) (G : Fin N → K₀)
    (g : ∀ i, Fin N → B i), (∀ i j, (g i j : K₀) = G j / θ i ^ 2) ∧ ∀ (k : Type) [Field k] (ρ : O →+* k) (r : ℕ)
      (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* k),
      (∀ l, IsLocalHom ρ ∧ (∀ a, e l (algebraMap O _ a) = ρ a) ∧ ∀ b, e l (δ _ b) = 0) →
      (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
        LinearIndependent k fun l j => e l (g (i l) j) := by
  obtain ⟨K, _, _, -, _, _, -, _, -, _, _, -, -, _, X, -, -, hadj, hx, hD, -⟩ := w332545 hL hK F F K₀ K₀ (.id _) t d d hF hF
    (fun _ => rfl) (by simp) ht ht
  replace hx : X.x ∈ Set.range (algebraMap K₀ K) := ⟨t, hx.symm⟩
  have ind := (w711236 hK F K₀ hF K X d hadj hx hD).2.2
  have reg := w165256 hL hK F K₀ hF K X d hadj hx hD 2
  let V : Submodule F K₀ := ((X.R (2 : ℕ) 0).restrictScalars F).comap (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  have : FiniteDimensional w687479 (X.R (2 : ℕ) 0) := hL.w581873 w687479 K _
  have : FiniteDimensional F V := Module.rank_lt_aleph0_iff.1 ((rank_le (n := finrank w687479 (X.R (2 : ℕ) 0))
    fun s hs => by
      have h1 := ind _ _ ((hs.map' V.subtype V.ker_subtype).comp _ s.equivFin.symm.injective)
      simpa using (LinearIndependent.of_comp (X.R (2 : ℕ) 0).subtype
        (v := fun j => ⟨algebraMap K₀ K (s.equivFin.symm j).1, (s.equivFin.symm j).1.2⟩)
        (by exact h1)).fintype_card_le_finrank).trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨G, hG⟩ := w135607.v922057 w054894 (w209384 hK w054894) F K₀ hF O d hO (fun h => by simp [h] at ht) n B θ
    ⟨hB.patch, hB.cover⟩ 2 _ _ ((finBasis F V).linearIndependent.map' V.subtype V.ker_subtype) fun φ => by
      rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]
      exact reg φ
  have hg : ∀ i j, G j / θ i ^ 2 ∈ B i := fun i j => by
    simpa [Pi.single_apply] using (hG.2.2 (Pi.single j 1)).1 (fun l => by
      rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) i
  obtain ⟨g, hg⟩ : ∃ g : ∀ i, Fin _ → B i, ∀ i j, (g i j : K₀) = G j / θ i ^ 2 := ⟨fun i j => ⟨_, hg i j⟩, fun _ _ => rfl⟩
  refine ⟨_, G, g, hg, fun k _ ρ r i e he w713276 => Fintype.linearIndependent_iff.2 fun c hc l₀ => by_contra fun h₀ => ?_⟩
  obtain ⟨Q, hQ⟩ := w330918.w965236 (K := w687479) O
  let ι : O →+* Q := ((algebraMap F w687479).comp O.subtype).codRestrict Q fun a => (hQ a).2 a.2
  have : IsLocalHom ι := ⟨fun a h => by
    obtain ⟨u, hu⟩ := h.exists_left_inv
    have h1 : (u : w687479) * algebraMap F w687479 a = 1 := congrArg Subtype.val hu
    have h2 : (a : F)⁻¹ ∈ O := (hQ _).1 (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_left h1]; exact u.2)
    exact .of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ ((_root_.map_ne_zero _).1 (right_ne_zero_of_mul_eq_one h1))))⟩
  have := (he l₀).1
  have := v417229 Q
  have w644784 : ∀ l l', ∃ (w : k) (b : B (i l)) (s₀ : B (i l')), w ≠ 0 ∧ ∀ s a : B (i l'), l ≠ l' → e l' s ≠ 0 →
      (s : K₀) * b = a → e l' s * w = e l' s₀ * (e l' s * e l b - e l' a) := fun l l' => by
    rcases eq_or_ne l l' with h | h
    · exact ⟨1, 0, 0, one_ne_zero, fun _ _ h' => absurd h h'⟩
    obtain ⟨b, hb⟩ := not_forall.1 (mt (w713276 l l') h)
    by_cases h1 : ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a
    · obtain ⟨s₀, a₀, h2, h3⟩ := h1
      refine ⟨_, b, s₀, sub_ne_zero.2 fun h4 => hb ⟨s₀, a₀, h2, h3, h4⟩, fun s a _ _ h4 => ?_⟩
      have h5 := congrArg (e l') (show s * a₀ = s₀ * a from Subtype.ext (by
        push_cast; rw [← h3, ← h4, mul_left_comm]))
      rw [map_mul, map_mul] at h5
      linear_combination -h5
    · exact ⟨1, b, 0, one_ne_zero, fun s a _ h2 h3 => absurd ⟨s, a, h2, h3⟩ h1⟩
  choose w b s₀ w579066 hw using w644784
  choose Z w512847 using fun l => (hB.patch (i l)).fin.out
  obtain ⟨A, φ, h1, h2⟩ := w156835 ρ ((residue Q).comp ι) (Finset.univ.image c ∪
    (Finset.univ.image (fun p : Fin r × Fin r => w p.1 p.2) ∪ Finset.univ.biUnion fun l => (Z l).image (e l)))
  have mem : ∀ l b, e l b ∈ A := fun l b => by
    have hb : b ∈ Algebra.adjoin O (Z l : Set (B (i l))) := w512847 l ▸ trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact (h2 _ (by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
                                  exact .inr (.inr ⟨l, Finset.mem_univ _, x, hx, rfl⟩))).1
    | algebraMap a => exact (he l).2.1 a ▸ (h1 a).1
    | add x y _ _ hx hy => exact map_add (e l) x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul (e l) x y ▸ mul_mem hx hy
  choose c1 c2 using fun l => h2 (c l) (by simp)
  refine c2 l₀ h₀ (Fintype.linearIndependent_iff.1 (hC F K₀ hF K X d hadj hx hD O Q ι hO hQ (fun _ => rfl) n B θ δ hB _ G g
    hG hg r i (fun l => φ.comp ((e l).codRestrict A (mem l))) (fun l => ⟨fun a => ?_, fun b => ?_⟩) fun l l' h => ?_)
    (fun l => φ ⟨c l, c1 l⟩) (funext fun j => ?_) l₀)
  · exact (congrArg φ (Subtype.ext ((he l).2.1 a))).trans (h1 a).2
  · exact (congrArg φ (Subtype.ext ((he l).2.2 b))).trans (map_zero φ)
  · refine by_contra fun hl => ?_
    obtain ⟨s, a, h3, h4, h5⟩ := h (b l l')
    obtain ⟨w247127, w187560⟩ := h2 (w l l') (by simp only [Finset.mem_union, Finset.mem_image]
                                                 exact .inr (.inl ⟨(l, l'), Finset.mem_univ _, rfl⟩))
    have w911673 := congrArg φ (show (⟨_, mem l' s⟩ * ⟨_, w247127⟩ : A) = ⟨_, mem l' (s₀ l l')⟩ * (⟨_, mem l' s⟩ * ⟨_, mem l (b l l')⟩ -
      ⟨_, mem l' a⟩) from Subtype.ext (hw l l' s a hl (fun h7 => h3 ((congrArg φ (Subtype.ext h7)).trans (map_zero φ))) h4))
    rw [map_mul, map_mul, map_sub, map_mul] at w911673
    exact mul_ne_zero h3 (w187560 (w579066 l l')) (w911673.trans (mul_eq_zero_of_right _ (sub_eq_zero.2 h5)))
  · have h3 := congrArg φ (show ∑ l, (⟨_, c1 l⟩ * ⟨_, mem l (g (i l) j)⟩ : A) = 0 from Subtype.ext (by
      simpa using congrFun hc j))
    simp only [map_sum, map_mul, map_zero] at h3
    rw [Finset.sum_apply]
    exact h3

end w439130.w893729.v240138
