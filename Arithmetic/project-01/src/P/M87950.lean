import P.M11232
import P.M05034
set_option autoImplicit false
noncomputable section
namespace w675311.K.w075678
open Matrix IntermediateField Set w341306 w341306.w000506 w740347.w196953.J
open w848704 (w687479)

theorem up {k K L ι κ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Fintype ι] [Fintype κ] (a x : ι → K) (b y : κ → K) (h : ∀ D : Derivation k K K, ∑ i, a i * D (x i) = ∑ i, b i * (D (y i) / y i))
    (D : Derivation k L L) : ∑ i, algebraMap K L (a i) * D (algebraMap K L (x i)) =
      ∑ i, algebraMap K L (b i) * (D (algebraMap K L (y i)) / algebraMap K L (y i)) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun l => ?_)
  have := h (l.compDer (D.compAlgebraMap K))
  simp only [div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, map_sub, map_sum, map_smul, smul_eq_mul] at this ⊢
  exact sub_eq_zero.2 this
theorem v886128 (w015032 : w752521) {k Q K : Type} [Field k] [CharZero k] [Field Q] [Field K] [Algebra k Q] [Algebra k K] [Algebra Q K]
    [IsScalarTower k Q K] [Algebra.IsAlgebraic k Q] (D : Derivation k K K) : ∃ D' : Derivation Q K K, ∀ x, D' x = D x := by
  have : ∀ c, D (algebraMap Q K c) = 0 := fun c => ((w015032 k K).1 ∅ _).1
    (((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := K)).tower_top _) D fun _ h => h.elim
  exact ⟨Derivation.mk' { toFun := D, map_add' := D.map_add, map_smul' := fun c x => by simp [Algebra.smul_def, this] } D.leibniz,
    fun _ => rfl⟩
theorem w642268 {A L : Type} [CommRing A] [Field L] [Algebra A L] (O : ValuationSubring L) (h : ∀ a, algebraMap A L a ∈ O) {x : L}
    (hx : IsIntegral A x) : x ∈ O := by
  letI : Algebra A O := ((algebraMap A L).codRestrict O h).toAlgebra
  have : IsScalarTower A O L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  exact y.2
theorem v791575 {L : Type} [Field L] (O : ValuationSubring L) {z : L} (h : z ≠ 0) : O.valuation z = 1 ↔ z ∈ O ∧ z⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h)), le_antisymm_iff]

theorem v044035 (o : w914356) (w138154 : w867291) (w544947 : ∀ {L : Type} [Field L] (O : ValuationSubring L) {p q : ℕ} (T : Matrix (Fin p) (Fin q) L)
      (S : Matrix (Fin q) (Fin p) L), T * S = 1 → ∃ (I : Fin p → Fin q) (M : Matrix (Fin p) (Fin p) L),
        M * T.submatrix id I = 1 ∧ ∀ b i, (M * T) b i ∈ O)
    (k K K' : Type) [Field k] [CharZero k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra k w687479] [Algebra w687479 K']
    [Algebra K K'] [Algebra K' (AlgebraicClosure K)] [IsScalarTower k w687479 K'] [IsScalarTower k K K']
    [IsScalarTower k K' (AlgebraicClosure K)] [IsScalarTower K K' (AlgebraicClosure K)] [Algebra.IsAlgebraic k w687479]
    (top : adjoin w687479 (range (algebraMap K K')) = ⊤) (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K) (π : (Fin m → Fin p) → K)
    (fg : w803620.v021549 k K) (fin : 𝒯.Finite) (hT : ∀ T ∈ 𝒯, T.Finite ∧ adjoin k T = ⊤) (w465623 : AlgebraicIndependent k τ) (w837908 : π ≠ 0)
    (fr : ∀ O : ValuationSubring K, Over k O → w410675 k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) :
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O →
      ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ M ∈ O := by
  classical
  have w015032 := o.w643805
  have gen : ∀ (S : Set K) (S' : Set K'), adjoin k S = ⊤ → algebraMap K K' '' S ⊆ S' → adjoin w687479 S' = ⊤ := fun S S' h l =>
    top_le_iff.1 (top ▸ adjoin_le_iff.2 (by
      rintro _ ⟨x, rfl⟩
      exact (adjoin_le_iff (T := ((adjoin w687479 S').restrictScalars k).comap (IsScalarTower.toAlgHom k K K'))).2
        (fun s q => subset_adjoin w687479 S' (l ⟨s, q, rfl⟩)) (h ▸ mem_top : x ∈ adjoin k S)))
  choose q P A z D h1 h2 using fun T : 𝒯 => o.w918740 k K T (hT _ T.2).1 (hT _ T.2).2
  have := fin.fintype
  let e := (Fintype.equivFin (Σ T : 𝒯, Fin (q T))).symm
  let B := fun x : Σ T : 𝒯, Fin (q T) => Algebra.adjoin w687479 (algebraMap K K' '' A x.1 x.2)
  have w953869 : ∀ x, IsFractionRing (B x) K' := fun x => IsFractionRing.of_field _ _ fun y => by
    obtain ⟨a, p, b, q, rfl⟩ := (mem_adjoin_iff_div).1
      (gen _ _ (hT _ x.1.2).2 (image_mono (h1 x.1 x.2).2.1) ▸ mem_top : y ∈ adjoin w687479 (algebraMap K K' '' A x.1 x.2))
    exact ⟨⟨a, p⟩, ⟨b, q⟩, rfl⟩
  obtain ⟨M, f, M0, w085608, c1, c2⟩ := w138154 K' p m _ (fun ν => B (e ν)) (fun a => algebraMap K K' (τ a)) (fun I => algebraMap K K' (π I))
    (by
      obtain ⟨S, h⟩ := fg
      exact ⟨S.image (algebraMap K K'), gen S _ h (Finset.coe_image).ge⟩)
    (fun ν => by
      obtain ⟨S, h⟩ := (h1 (e ν).1 (e ν).2).1
      refine ⟨S.image (algebraMap K K'), le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)⟩
      · rw [Finset.coe_image, ← h]
        exact image_mono Algebra.subset_adjoin
      · rintro _ ⟨x, hx, rfl⟩
        rw [Finset.coe_image]
        exact Algebra.adjoin_le (S := ((Algebra.adjoin w687479 (algebraMap K K' '' S)).restrictScalars k).comap
          (IsScalarTower.toAlgHom k K K')) (fun s q => Algebra.subset_adjoin (R := w687479) ⟨s, q, rfl⟩) (h ▸ hx : x ∈ Algebra.adjoin k S))
    ((w465623.map' (f := IsScalarTower.toAlgHom k K K') (algebraMap K K').injective).extendScalars w687479)
    (fun h => w837908 (funext fun I => (map_eq_zero _).1 (congrFun h I))) fun O w628036 => by
      obtain ⟨q', y, t, a1, a2, a3⟩ := fr (O.comap (algebraMap K K')) fun a => by
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k w687479 K']
        exact w628036 _
      refine ⟨q', fun i => algebraMap K K' (y i), fun a i => algebraMap K K' (t a i), fun i => ⟨(map_ne_zero _).2 (a1 i).1,
        fun ⟨ν, h⟩ => ?_⟩, fun D a => ?_, fun i I => ?_⟩
      · have := (v791575 _ (a1 i).1).1 ((a1 i).2 ⟨_, (e ν).1.2, fun s r => h (Algebra.subset_adjoin ⟨s, (h1 _ _).2.1 r, rfl⟩)⟩)
        exact (v791575 _ ((map_ne_zero _).2 (a1 i).1)).2 ⟨this.1, map_inv₀ (algebraMap K K') (y i) ▸ this.2⟩
      · simpa using up (fun _ : Unit => 1) (fun _ => τ a) (t a) y (fun D => by simpa using a2 D a) (D.restrictScalars k)
      · have := a3 i I
        rw [ValuationSubring.mem_comap] at this
        simpa [w668941, w292640] using this
  have w731930 := IsScalarTower.algebraMap_apply K K' (AlgebraicClosure K)
  simp only [w292640] at c1 c2
  obtain ⟨r, g, w586492, hn⟩ := o.w251215 k K p M τ (algebraMap K' _ f) M0 ((map_ne_zero _).2 w085608) w465623.ne_zero
  refine ⟨r, g, w586492, fun O w628036 => hn O _ ?_⟩
  rintro O' rfl i
  have w370869 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact w628036 a
  have w800003 : Over w687479 (O'.comap (algebraMap K' _)) := fun a => w642268 (A := k) _ (fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact w370869 c) ((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K')).isIntegral
  by_cases c : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨T, t1, t2⟩ := c
    obtain ⟨ν, hν⟩ := h2 ⟨T, t1⟩ _ w628036 t2
    obtain ⟨-, -, w357546, w456038⟩ := h1 ⟨T, t1⟩ ν
    have w915672 := c2 (e.symm ⟨⟨T, t1⟩, ν⟩)
    rw [e.apply_symm_apply] at w915672
    simp only [B] at w915672
    generalize z ⟨T, t1⟩ ν = z, D ⟨T, t1⟩ ν = D at w357546 w456038
    obtain ⟨δ, hδ⟩ := (w015032 k K).2.1 p τ w465623
    obtain ⟨I, N, e1, e2⟩ := w544947 O' (of fun a i => algebraMap K _ (D i (τ a))) (of fun i b => algebraMap K _ (δ b (z i))) (by
      ext a b
      have := congrArg (algebraMap K (AlgebraicClosure K)) (((w015032 k K).2.2 K).2 _ z D w357546.tb w357546.dual (δ b) (τ a))
      simpa [hδ, mul_apply, one_apply, apply_ite (algebraMap K (AlgebraicClosure K)), eq_comm] using this)
    have ex : ∀ b, ∃ D' : Derivation w687479 K' K', ∀ x, D' (algebraMap K K' x) = algebraMap K K' (D (I b) x) := fun b => by
      obtain ⟨D₁, h⟩ := ((w015032 k K').2.2 K).1 (D (I b))
      obtain ⟨D₂, h'⟩ := v886128 (Q := w687479) w015032 D₁
      exact ⟨D₂, fun x => (h' _).trans (h x)⟩
    choose D' hD using ex
    have w := w642268 (O'.comap (algebraMap K' _)) (fun ⟨a, h⟩ => by
      show a ∈ _
      induction h using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨x, h, rfl⟩ := h
        rw [ValuationSubring.mem_comap, ← w731930]
        exact hν h
      | algebraMap c => exact w800003 c
      | add x y _ _ u v => exact add_mem u v
      | mul x y _ _ u v => exact mul_mem u v) (w915672 D' (fun b a h => by
      induction h using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨x, h, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨_, (w456038 _).2.2 x h, (hD b x).symm⟩
      | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
      | add x y _ _ u v => rw [map_add]; exact add_mem u v
      | mul x y s t u v => rw [Derivation.leibniz]; exact add_mem (mul_mem s v) (mul_mem t u)) i)
    refine w069828 z (fun b i => _ * algebraMap K _ (z i)) N (fun i => ⟨w357546.tb.1.ne_zero i, fun _ =>
      (v791575 _ (w357546.tb.1.ne_zero i)).2 ⟨hν (w456038 i).1, hν (w456038 i).2.1⟩⟩) (fun b i => mul_mem (e2 b i) (hν (w456038 i).1)) (fun D₁ b => ?_) ?_
    · simp only [((w015032 k _).2.2 K).2 _ z D w357546.tb w357546.dual D₁ (τ _), mul_assoc, mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul,
        mul_div_cancel₀ _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).2 (w357546.tb.1.ne_zero _))]
      exact Finset.sum_comm
    · rw [← map_pow]
      refine (O'.valuation_le_iff _ _).2 ⟨⟨_, w⟩, ?_⟩
      have d := congrArg det e1
      rw [det_mul, det_one, ← det_transpose (submatrix _ _ _), mul_comm] at d
      have d' : algebraMap K' (AlgebraicClosure K) (w707046 D' fun a => algebraMap K K' (τ a)) * N.det = 1 := by
        rw [← d, w707046, RingHom.map_det]
        congr 2
        ext a b
        simp [hD, ← w731930]
      simp only [map_mul, map_pow, ← w731930]
      rw [mul_assoc, ← mul_pow, d', one_pow, mul_one]
  · obtain ⟨y, N, v2, v1⟩ := c1 _ w800003
    choose q' z c' c1 w915672 using fun b => o.w316949 k K O' (algebraMap K' _ (y b)) w370869
    refine w069828 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c' x.1 x.2 else 0)
      (N.map (algebraMap K' _)) (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h c⟩) (fun b x => ?_)
      (fun D b => (Eq.trans ?_ (w915672 b D)).trans (w654244 c' (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) ?_
    · split_ifs
      · exact (c1 x.1 x.2).2
      · exact O'.zero_mem
    · simpa [← w731930] using up (N b) (fun a => algebraMap K K' (τ a)) (fun _ : Unit => 1) (fun _ => y b) (fun D => by
        obtain ⟨D₂, h⟩ := v886128 (Q := w687479) w015032 D
        simpa [h] using (v2 b).2 D₂) D
    · have := v1 i
      rw [← map_pow] at this ⊢
      obtain ⟨x, hx⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 this
      refine (O'.valuation_le_iff _ _).2 ⟨⟨_, x.2⟩, ?_⟩
      have := congrArg (algebraMap K' (AlgebraicClosure K)) hx
      rw [map_mul, map_mul, map_pow, RingHom.map_det, ← w731930] at this
      exact this

theorem top (o : w914356) (w138154 : w867291) (w544947 : ∀ {L : Type} [Field L] (O : ValuationSubring L) {p q : ℕ} (T : Matrix (Fin p) (Fin q) L)
      (S : Matrix (Fin q) (Fin p) L), T * S = 1 → ∃ (I : Fin p → Fin q) (M : Matrix (Fin p) (Fin p) L),
        M * T.submatrix id I = 1 ∧ ∀ b i, (M * T) b i ∈ O) : w446166 := by
  intro K _ _
  have al : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  letI : Algebra w687479 (AlgebraicClosure K) := (IsAlgClosed.lift (R := ℚ) (S := w687479) (M := AlgebraicClosure K)).toRingHom.toAlgebra
  let K' := adjoin w687479 (range (algebraMap K (AlgebraicClosure K)))
  letI : Algebra K K' := ((algebraMap K (AlgebraicClosure K)).codRestrict K' fun x => subset_adjoin _ _ ⟨x, rfl⟩).toAlgebra
  letI : Algebra ℚ K' := ((algebraMap K K').comp (algebraMap ℚ K)).toAlgebra
  exact @v044035 o w138154 w544947 ℚ K K' _ _ _ _ _ _ _ _ _ _ (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _))
    (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)) (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _))
    (IsScalarTower.of_algebraMap_eq fun _ => rfl) al (lift_injective K' (by
      rw [lift_adjoin, lift_top, ← range_comp]
      rfl))
end w675311.K.w075678
