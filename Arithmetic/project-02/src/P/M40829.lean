module
public import P.M14739
public import P.M44221
public import P.M05425

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w736352
open MvPolynomial w473788
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

theorem w574982 (G : ω.w606158) (hρ : v178736 ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.v294081 K}
    {p : G.v294081 E} (h : P.w440010 E p) : P.w440010 E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.w508735 hρ (IsScalarTower.toAlgHom k E L) (v294081.w627354 p)
  obtain ⟨u, -, hrep⟩ := hm.w317189 (v294081.w627354 (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, w883088.w465852 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    w883088.w075495 (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem w712733 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := w883088.w075495 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have w990265 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [w990265, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem w854602 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, w513829⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J w513829 => h J w513829)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem w072865 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.v294081 L}
    {y y' : Fin (r + 1) → L} (hy : V.v753664 y) (hy' : V.v753664 y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.w317189 hy'
  rw [w883088.w465852 hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem w713358 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end w736352

open MvPolynomial w473788

theorem w083511 : w736352 := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, w188202, w354098, w292249, w395006, w163277, hmax⟩ := w736352.w278811 G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := w883088.w384627 k E K L
  let Z : G.v294081 K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨w737203, z, hz, w202654⟩ := w473788.v294081.w940428 hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have w745958 : ω.w402805 w737203 ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((w883088.w075495 (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have w283548 : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, w737203, ζ, w745958, w283548, ?_⟩
  intro q hq
  obtain ⟨w626589, w348626, w969426⟩ := w810767 q w737203 q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X w737203 * w626589 with w880091
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E w737203).mul w348626
  have w146387 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y w737203 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [w880091, map_mul, aeval_X, hy, one_mul, w969426 R y hy]
  have w307765 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y w737203 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [w880091, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y w737203 ≠ 0 →
      aeval y Q = y w737203 ^ (1 + q.totalDegree) * aeval ((y w737203)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← w146387 _ (by simp [hy]), w883088.w465852 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [w146387 z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (w883088.w075495 K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have w012486 : W.w440010 E W := fun _ _ _ h => h
  have w459039 : ∀ (p : G.v294081 E) (x : Fin (r + 1) → E), P.w440010 E p → p.v753664 x →
      ∃ (s : G.v294081 E) (c : Fin (r + 1) → E) (j : Fin G.n), W.w440010 E s ∧ s.v753664 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let w066048 := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.w897823 hρ i i' hi (w736352.w574982 G hρ (L := L) hPp) w012486
    obtain ⟨b, δ, x', w807015, hx', w943137, hxc, -⟩ := S.w196662 hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (w066048 - W)).v753664 w354098 := by
      rw [sub_sub_cancel]; exact w395006
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ w807015 w943137).trans (w163277.trans (w736352.w488274 G hρ hx' p hsub w292249.2.1))
    have S' := S.w025440 w807015 hx' w943137.2.1 hxc.2.1 ht
    have w363348 : aeval Z.1.rep Q ≠ 0 := w736352.w072865 w202654 (w473788.v294081.w627354 Z) hQ hQz
    have hpW : aeval (w066048 - W).1.rep Q ≠ 0 := fun h0 => w363348 (S' Q _ hQ h0)
    have hxL : w066048.v753664 fun l => IsScalarTower.toAlgHom k E L (x l) := G.w508735 hρ _ hpx
    obtain ⟨j, w702372, hjl⟩ := G.complete L w066048 W _ _ hxL w395006
    have w361782 := G.sound L w066048 W _ _ hxL w395006 j w702372 hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) w354098) (G.law j l)) Q ≠ 0 :=
      w736352.w072865 (w473788.v294081.w627354 _) w361782 hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have w119295 : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, w736352.w712733]
    have hT' : aeval w354098 T ≠ 0 := by rw [w119295]; exact hT
    let A := (aeval w354098 : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let w989778 : Fin (r + 1) → A := fun l => ⟨w354098 l, X l, aeval_X w354098 l⟩
    have w252994 : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval w989778 p : A) : L) = aeval w354098 p := fun p =>
      (w883088.w075495 A.val w989778 p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval w354098 : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have w146135 : aeval w989778 T ≠ 0 := fun h0 => hT' (by rw [← w252994, h0]; rfl)
    obtain ⟨φ, hφ⟩ := w736352.w854602 (E := E) w146135
    let c : Fin (r + 1) → E := fun l => φ (w989778 l)
    have w692752 : φ (aeval w989778 T) = aeval c T := (w883088.w075495 φ w989778 T).symm
    have w549761 : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval w989778 (ρ i) = 0 := Subtype.val_injective
        ((w883088.w075495 (A.val.restrictScalars k) w989778 (ρ i)).symm.trans (w292249.2.2 i))
      have h2 := w883088.w075495 (φ.restrictScalars k) w989778 (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c w188202 = 1 := by
      have : w989778 w188202 = 1 := Subtype.ext w292249.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := w473788.v294081.w345183 (ω := ω) hρ w549761 ⟨w188202, w292249.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.w440010 E s :=
      w473788.v294081.w068481 (A.val) Subtype.val_injective φ w989778 w395006 hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := w119295 (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← w692752]
    exact hφ
  obtain ⟨w046264, w068228, hcov⟩ := w736352.w575774 G hρ hP (fun s => W.w440010 E s) Q hQ (by omega) w459039
  refine ⟨w046264.length, fun j => (w046264.get j).1, fun j => ((w046264.get j).2 w737203)⁻¹ • (w046264.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, w070144, w611094⟩ := w068228 _ (List.get_mem w046264 j)
    have hy0 : (w046264.get j).2 w737203 ≠ 0 := fun h0 => w611094 (w307765 _ h0)
    have hx1 : (((w046264.get j).2 w737203)⁻¹ • (w046264.get j).2) w737203 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have w708344 := w070144.smul (inv_ne_zero hy0)
    refine ⟨w708344, ?_, ?_⟩
    · have w717890 : P.w440010 E P := fun _ _ _ h => h
      have w649985 := G.w897823 hρ i i' hi w717890 (w736352.w574982 G hρ (L := K) hWs)
      have w718637 := (w473788.v294081.w486827 w202654 w708344 hz.2.1 hx1).1 w649985
      intro q' hq'
      apply w718637
      have := w883088.w075495 K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at w611094
      exact right_ne_zero_of_mul w611094
  · intro O hE hint
    obtain ⟨t, ht, w598112, w578721⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, w611094⟩ := w068228 _ ht
    have hy0 : (w046264.get j).2 w737203 ≠ 0 := fun h0 => w611094 (w307765 _ h0)
    have w307458 : aeval (w046264.get j).2 Q = (w046264.get j).2 w737203 * aeval (w046264.get j).2 w626589 := by
      rw [w880091, map_mul, aeval_X]
    have ha0 : aeval (w046264.get j).2 w626589 ≠ 0 := fun h0 => w611094 (by rw [w307458, h0, mul_zero])
    have hinv : ((w046264.get j).2 w737203)⁻¹ ∈ O := by
      have : ((w046264.get j).2 w737203)⁻¹ = aeval (w046264.get j).2 w626589 * (aeval (w046264.get j).2 Q)⁻¹ := by
        rw [w307458, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (w736352.w713358 O hE w598112 w626589) w578721
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (w598112 l)
    · have h := hQs _ hy0
      have : (aeval (((w046264.get j).2 w737203)⁻¹ • (w046264.get j).2) q)⁻¹ =
          (w046264.get j).2 w737203 ^ (1 + q.totalDegree) * (aeval (w046264.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (w598112 w737203) _) w578721

end w387988.w430892
