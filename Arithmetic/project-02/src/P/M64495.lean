module
public import P.M84168
public import P.M69488
public import P.M81526

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial w439130.V.w618655

namespace w932462

theorem w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem w967015 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => w398365 w513829.1 x) hi b).trans (w513829.2 b)

theorem w954075 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have w759487 : id ≤ G := fun x => w398365 hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le w759487 (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le w759487 (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem w730385 {S : w192698} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.w534570 g θ) :
    S.w534570 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, w611074, w741145⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, w611074.mono h, w741145⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem w096332 {S : w192698} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.v294081 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.w470033 g δ o b T) : S.w470033 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem w392330 {G G' : ℕ → ℕ} (hAC : w578328) (hIS : w794795) (w513829 : v383889 1 G G')
    (hT : v483322 G) (hRS : w810085 G) (w190408 : w314576 G) (w226031 : w880061 G)
    (S : w192698) (g : ℕ) (θ : S.k) (hS : S.w534570 g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (w512847 : S.w470033 g Z w737203 ζ T₀) (w336062 : S.w213036 Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.w778601 g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, v992012 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.v294081 S.E) (w660904 : Fin (S.r + 1) → S.E), s.v753664 w660904 →
        (∀ l, w536890 (G^[4] g) fun _ : Unit => w660904 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.v089970 τ s)).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.w402805 o' y ∧
          (∀ l, w854558 (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.v080867 b o' y D') =
              n • ∑ b, Γ.lam i b • S.w911943 D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.v089970 τ s)).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            w737083 S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := w513829.1
  have w890316 : v074912.v801307 G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, w024234, hA⟩ :=
    w679306 hAC hG hT hRS w190408 w226031 S g θ hS K₀ Z w737203 ζ T₀ w512847 w336062 Ω C P o ξ Γ
  refine ⟨q, hqb, w024234, fun s w660904 hs w336925 w926297 => ?_⟩
  obtain ⟨A, w346887, w463607, w117268, w061022, w692411, w287946⟩ := hA s w660904 hs w336925 w926297
  choose! a' w974190 w680947 w428092 hya w627908 hsa using w061022
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 w346887
  let e := A.equivFin
  have w377406 : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => w398365 hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, w095202, hzs⟩ := w192698.w370454 S w890316 hG (w730385 w377406 hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => w680947 (e.symm i).1) (fun i => w627908 _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have w158840 : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (w428092 _ (e.symm i).2).symm
  have w915863 : (∑ a ∈ A, a).v753664 fun l => algebraMap C Ω (z l) := by
    rw [← w158840]
    exact S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) w095202
  have w646642 : S.ω.w402805 o' fun l => algebraMap C Ω (z l) :=
    w178686.w864281 (IsScalarTower.toAlgHom S.k C Ω) hz
  have w832365 := w954075 hG g
  refine ⟨A.card, o', z, hn, w463607.trans (w967015 w513829 (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact w967015 w513829 (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have w724196 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (w724196 p) (w724196 p')
    apply w398850 (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have w780738 : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have w063764 : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => w117268 σ w780738 a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.v439727 S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.v294081 Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.v439727 S.homogeneous _ h
      rw [w063764] at hs
      have w773589 : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have w010752 : (∑ a ∈ A, a).v753664 fun l => σ (algebraMap C Ω (z l)) := by
        rw [← w773589]; exact S.G.w508735 S.homogeneous (σ : Ω →ₐ[S.k] Ω) w915863
      obtain ⟨c, -, hc⟩ := w915863.w317189 w010752
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' w704827 i
    rw [w458448.w085128 S.ω Γ.lam o' z D' D w704827 i]
    have w573381 : ∀ b, S.ω.v080867 b o' (fun l => algebraMap C Ω (z l)) D = S.w911943 D (∑ a ∈ A, a) b := fun b => by
      rw [w192698.w911943, S.G.w326862 S.homogeneous b (D.restrictScalars S.k) w915863 w646642]
      rfl
    have hsum : ∀ b, S.w911943 D (∑ a ∈ A, a) b = ∑ a ∈ A, S.w911943 D a b := fun b => map_sum _ _ _
    simp only [w573381, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => w692411 a ha D i
  · intro O hE w592256
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ w915863).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := w287946 O hE w592256 a ha
    exact (hH a x hx).2 hxI

end w932462

end w387988.w430892
