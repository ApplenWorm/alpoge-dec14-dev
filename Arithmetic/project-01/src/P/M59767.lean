import P.M92316
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w740347.w645496
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal w816080 Matrix
noncomputable section
variable {σ : w816080} {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q]

theorem w118268 (Φ : w889322 ℚ Ω) {a : Ω} (ha : ¬ IsAlgebraic ℚ a) {L ι : Type} [Field L] [CharZero L] [Algebra Ω L] [Finite ι]
    (z : ι → L) (alg : Algebra.IsAlgebraic (adjoin Ω (Set.range z)) L) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Derivation ℚ L L) (y : Fin (n + 1) → L), w963519 ℚ D y ∧ ∀ i, y i ∈ adjoin Ω (Set.range z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range (algebraMap Ω L ∘ Φ.b) ∪ Set.range z := ⟨_, rfl⟩
  have s1 : ∀ a ∈ S, a ∈ (adjoin ℚ S).toSubfield := fun a h => subset_adjoin ℚ S h
  have s2 : ∀ c, c ∈ (adjoin ℚ S).toSubfield.comap (algebraMap Ω L) := fun c => w750255 (Ω := ℚ) (s := Set.range Φ.b) _
    (fun q => SubfieldClass.ratCast_mem _ q) (Set.forall_mem_range.2 fun i => s1 _ (hS.ge (Or.inl ⟨i, rfl⟩))) (Φ.top.ge mem_top)
  have le : (adjoin Ω (Set.range z)).toSubfield ≤ (adjoin ℚ S).toSubfield := fun c hc =>
    w750255 (Ω := Ω) (s := Set.range z) (adjoin ℚ S).toSubfield s2 (fun c h => s1 _ (hS.ge (Or.inr h))) hc
  obtain ⟨n, y, tb, hy⟩ := w551680 (K := ℚ) (s := S) (((Set.finite_range _).union (Set.finite_range z)).subset hS.le)
    ⟨fun c => (alg.isAlgebraic c).ringHom_of_comp_eq (S := adjoin ℚ S)
      (Subfield.inclusion le) (RingHom.id L) (RingHom.injective _) rfl⟩
  cases n with
  | zero =>
    exact (ha ((isAlgebraic_algHom_iff (algebraMap Ω L).toRatAlgHom (algebraMap Ω L).injective).1
      ((tb.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic _))).elim
  | succ n =>
    choose D hD using fun a => w917704 tb fun b => if a = b then 1 else 0
    refine ⟨n, D, y, ⟨tb, hD⟩, fun i => ?_⟩
    obtain ⟨j, h⟩ | h := hS.le (hy i)
    · rw [← h]; exact IntermediateField.algebraMap_mem _ (Φ.b j)
    · exact subset_adjoin _ _ h

abbrev wt (Φ : w889322 ℚ Ω) {L : Type} [Field L] [Algebra Ω L] {l m : ℕ} (b : Fin l → Ω) (c w ν : ℕ) (z : Fin m → Fin (Φ.M + 1) → L)
    (O : ValuationSubring L) : O.ValueGroup :=
  max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, w874281 O ((v987712 Φ.F)^[ν] (z i)) ^ w
theorem w242600 (loc : w025473) (Φ : w889322 ℚ Ω) {L τ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Ω L] [Fintype τ] {l m n : ℕ}
    (b : Fin l → Ω) (c w ν : ℕ) {z : Fin m → Fin (Φ.M + 1) → L} {D : Fin (n + 1) → Derivation ℚ L L} {y : Fin (n + 1) → L}
    (w074208 : w963519 ℚ D y) (E : IntermediateField Ω L) (hy : ∀ i, y i ∈ E) (w111714 : ∀ i j, z i j ∈ E) (w730209 : ∀ i, Φ.I ≤ w001567 Ω (z i))
    (z0 : ∀ i ν, (v987712 Φ.F)^[ν] (z i) ≠ 0) (g : τ → L) (w269027 : ∀ J, g J ∈ E) (hg : ∀ J, w799124 D (g J) (Φ.δ ^ ν) (wt Φ b c w ν z)) :
    ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, w527511 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) →
      ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ w874281 O g ^ Φ.δ ^ ν ≤ O.valuation (w527511 D u) ^ Φ.δ ^ ν *
        (wt Φ b c w ν z O * max 1 (w874281 O (algebraMap Ω L ∘ Fin.append Φ.b b)) ^ Φ.δ ^ ν) := by
  obtain ⟨l₁, s, s0, w392112, hs⟩ : w566471 E (wt Φ b c w ν z) :=
    ((w566471.opt (a := algebraMap Ω L ∘ b) fun i => E.algebraMap_mem (b i)).pow (c * Φ.δ ^ ν)).mul
      (w566471.v227210 (fun i => (w566471.v376620 (z0 i ν) (w029557 E Φ.F ν (w111714 i))).pow w) Finset.univ)
  obtain ⟨l₂, s', -, w427734, hs'⟩ := w566471.v227210 (fun i => (w566471.v376620 (a := z i) (z0 i 0) (w111714 i)).pow w) Finset.univ
  obtain ⟨U, hU, hO⟩ := loc ℚ L n D y w074208 (E.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q) (Φ.δ ^ ν) _ _ _ _
    (g ∘ (Fintype.equivFin τ).symm) s s' (algebraMap Ω L ∘ Fin.append Φ.b b) hy (fun i => w269027 ((Fintype.equivFin τ).symm i)) w392112 w427734
    (fun i => E.algebraMap_mem (Fin.append Φ.b b i)) (pow_pos (two_pos.trans_le Φ.two) ν) s0
    (fun i O u h => (hg ((Fintype.equivFin τ).symm i) O u h).trans_eq (congrArg _ (hs O).symm)) fun O h1 h2 => by
      have h3 : w874281 O (algebraMap Ω L ∘ b) ≤ 1 :=
        Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (by simpa using h2 (Fin.natAdd _ i))
      simp only [hs, hs', wt]
      rw [max_eq_left h3, one_pow, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by
        rw [w743756 Φ O (fun q => by simpa using h1 q) (fun i => by simpa using h2 (Fin.castAdd _ i)) ν _ (w730209 i),
          pow_right_comm]
  exact ⟨U, hU, fun O h => by simpa only [hs, w704364] using hO O h⟩
theorem push (Φ : w889322 ℚ Ω) {L Q τ : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] [Fintype τ] {l l' m : ℕ}
    (e : L →ₐ[Ω] Q) (b : Fin l → Ω) (b' : Fin l' → Ω) (c w ν A : ℕ) (z : Fin m → Fin (Φ.M + 1) → L) (η j : L) (v : τ → L)
    (O : ValuationSubring Q) {O' : ValuationSubring L} (hO : O' = O.comap e.toRingHom)
    (h : w874281 O' (η • v) ^ A ≤ O'.valuation j ^ A * (wt Φ b c w ν z O' * max 1 (w874281 O' (algebraMap Ω L ∘ b')) ^ A)) :
    (∀ u, O'.valuation u = 1 → O.valuation (e u) = 1) ∧ O.valuation (e η ^ A) * w874281 O (e ∘ v) ^ A ≤ O.valuation (e j) ^ A *
      (wt Φ b c w ν (fun i => e ∘ z i) O * max 1 (w874281 O (algebraMap Ω Q ∘ b')) ^ A) := by
  subst hO
  obtain ⟨φ, w143137, w864767⟩ := w037336 e.toRingHom O
  have w779527 : ∀ {ι : Type} (b : ι → Ω), e.toRingHom ∘ algebraMap Ω L ∘ b = algebraMap Ω Q ∘ b := fun b =>
    _root_.funext fun i => e.commutes _
  refine ⟨fun u hu => (w864767 u).symm.trans (by rw [hu, map_one]), ?_⟩
  replace h := w143137 h
  rw [w698969] at h
  simp only [wt, map_pow, map_mul, map_prod, w143137.map_max, map_one, w864767, w513351 w143137 w864767, w779527] at h
  rw [map_pow, ← mul_pow]
  simp only [wt, ← w758065]
  exact h
theorem w729032 {B κ τ : Type} [Fintype B] [Fintype κ] [Fintype τ] {j : B → σ.Q} {u : B → κ → σ.Q} (fb : σ.w130151 j u 0)
    (v : τ → σ.Q) {g : σ.Q} (w586492 : g ≠ 0) (A : ℕ) {f c} (hb : w985791.w524132.w231710 σ f c) (key : ∀ O : ValuationSubring σ.Q, Over w687479 O →
      ∃ β, (∀ i, O.valuation (u β i) = 1) ∧ O.valuation g * w874281 O v ^ A ≤ O.valuation (j β) ^ A * f O) : A * σ.w868153 v ≤ c := by
  rcases eq_or_ne v 0 with rfl | v0
  · exact ((congrArg _ (σ.w130340 0)).trans (mul_zero _)).trans_le zero_le
  obtain ⟨_, _, v', v1, v2, -⟩ := σ.w141509 v A
  obtain ⟨_, _, t, -, t1, t2⟩ := hb
  simp only [← v1, ← t1] at key
  have m1 := σ.w532125 t (v2 v0) fb A 0 1 w586492 ∅ ∅ (fun O h => (key O h).imp fun _ h => by rw [pow_one]; exact h.2)
    (fun q _ => (key _ (σ.w827284 q)).imp fun _ h => ⟨h.1, by rw [pow_one]; exact h.2⟩) fun _ h => h.elim
  have w066881 := σ.w159508 v v' v0 A 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, v1]
  simp only [σ.w543841, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 w066881
  exact w066881.trans (m1.trans t2)
theorem v578396 {A m c w W : ℕ} {x β₁ β₂ H : ℝ≥0∞} (w160042 : 0 < A) (h1 : m ≤ A) (h2 : w ≤ W)
    (h : A * x ≤ (c * A : ℕ) * β₁ + m * (w * H) + A * β₂) : x ≤ c * β₁ + W * H + β₂ := by
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 w160042.ne') (natCast_ne_top _)).1 (h.trans ?_)
  rw [mul_add, mul_add, Nat.cast_mul, mul_comm (c : ℝ≥0∞) A, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 h1) (mul_le_mul' (Nat.cast_le.2 h2) le_rfl))) le_rfl
omit [CharZero Ω] in
theorem w237553 {L Q : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] (e : L →ₐ[Ω] Q) {M m r : ℕ} (P : Fin r → w387038 M Ω)
    (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (z : Fin m → Fin (M + 1) → L) (T : Subfield Q)
    (h1 : ∀ a, algebraMap Ω Q a ∈ T) (h2 : ∀ i j, e (z i j) ∈ T) :
    (C.map (algebraMap Ω Q) *ᵥ w401430 P fun i => e ∘ z i) = e ∘ (C.map (algebraMap Ω L) *ᵥ w401430 P z) ∧
      (∀ J, (C.map (algebraMap Ω L) *ᵥ w401430 P z) J ∈ adjoin Ω (Set.range z.uncurry)) ∧
      ∀ a ∈ adjoin Ω (Set.range z.uncurry), e a ∈ T := by
  refine ⟨_root_.funext fun J => ?_, fun J => sum_mem fun K _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => w713358 _ (z := z i) (fun j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) _), fun a h => w750255 (T.comap e.toRingHom)
      (fun c => by simpa using h1 c) (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j) h⟩
  simp only [Function.comp_apply, mulVec, dotProduct, w401430, map_sum, map_mul, map_prod, w734370, Matrix.map_apply,
    AlgHom.commutes]
theorem w556319 (Φ : w889322 ℚ Ω) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.w868153 (algebraMap Ω σ.Q ∘ y₀) ≠ 0) :
    ∃ a : Ω, ¬ IsAlgebraic ℚ a := not_forall.1 fun h => h₀ (w994914 fun p =>
  (IntermediateField.mem_bot.1 (Φ.reg (y₀ p) (h _))).imp fun q e =>
    (congrArg (algebraMap Ω σ.Q) e).symm.trans (map_ratCast (algebraMap Ω σ.Q) q))

theorem v537254 (w600593 : w760416) (loc : w025473) (w301740 : w884680) (Φ : w889322 ℚ Ω) (T : Subfield σ.Q) (hT : ∀ a ∈ T, w816339 a ∧ σ.w868153 ![1, a] ≠ ⊤)
    (w976298 : ∀ a, algebraMap Ω σ.Q a ∈ T) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.w868153 (algebraMap Ω σ.Q ∘ y₀) ≠ 0)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) :
    ∃ (A : v393366 Φ.I) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
      C.det ≠ 0 ∧ ∀ x : Fin m → Fin (Φ.M + 1) → σ.Q, (∀ i j, x i j ∈ T) →
        (∀ i ν, (v987712 Φ.F)^[ν] (x i) ≠ 0 ∧ σ.w868153 ((v987712 Φ.F)^[ν] (x i)) ≤ H) → v658437 Φ.I Φ.κ x → σ.w868153 (C *ᵥ w401430 (A.P a) x) ≤ C₀ := by
  obtain ⟨A, l, c, b, w, hA⟩ := w301740 Ω Φ
  obtain ⟨a₀, h₀⟩ := w556319 Φ y₀ h₀
  have k : ∀ {l : ℕ} (b : Fin l → Ω), ∃ β ≠ ⊤, w985791.w524132.w231710 σ (fun O => max 1 (w874281 O (algebraMap Ω σ.Q ∘ b))) β := fun b =>
    ⟨_, σ.w171330 (algebraMap Ω σ.Q ∘ b) fun j => (hT _ (w976298 (b j))).2, w712241 _⟩
  obtain ⟨β₁, f1, w456038⟩ := k b
  obtain ⟨β₂, f2, w475049⟩ := k (Fin.append Φ.b b)
  refine ⟨A, c * β₁ + (∑ a, w a : ℕ) * H + β₂, add_ne_top.2 ⟨add_ne_top.2 ⟨mul_ne_top (natCast_ne_top _) f1,
    mul_ne_top (natCast_ne_top _) hH⟩, f2⟩, fun a m => ?_⟩
  obtain ⟨C, hC, hN⟩ := hA a m m
  clear hA
  refine ⟨C.map (algebraMap Ω σ.Q), by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero], fun x hx hg hi => ?_⟩
  have w303567 : ∀ i, w985791.w524132.w231710 σ (w874281 · ((v987712 Φ.F)^[m] (x i))) H := fun i =>
    ⟨_, inferInstance, _, (hg i m).1, fun _ => rfl, (hg i m).2⟩
  have w824431 := ((w456038.pow (c * Φ.δ ^ m)).mul (w985791.w524132.w231710.v227210 fun i => (w303567 i).pow (w a))).mul (w475049.pow (Φ.δ ^ m))
  obtain ⟨L, _, _, _, e, z', hz, alg⟩ := w070653 (K := Ω) x.uncurry
  obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin (Φ.M + 1) → L, z' = z.uncurry := ⟨Function.curry z', rfl⟩
  obtain rfl : x = fun i => e ∘ z i := funext₂ fun i j => (hz (i, j)).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  obtain ⟨n, D, y, w074208, hy⟩ := w118268 Φ h₀ _ alg
  replace hi := w495463 e hi
  obtain ⟨η, w305028, w512593, hη⟩ := hN L n D y z w074208 hi hy
  clear hN
  obtain ⟨ev, w694725, eT⟩ := w237553 e (A.P a) C z T w976298 hx
  rw [ev]
  generalize C.map (algebraMap Ω L) *ᵥ w401430 (A.P a) z = v at hη w694725
  obtain ⟨U, hU, hO⟩ := w242600 loc Φ b c (w a) m (z := z) w074208 _ hy
    (fun i j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) (fun i => (hi.1 i).1)
    (fun i ν h => (hg i ν).1 ((w758065 e Φ.F ν (z i)).symm.trans (by rw [h]; exact _root_.funext fun _ => map_zero e)))
    (η • v) (fun J => mul_mem w305028 (w694725 J)) hη
  have fb := w600593 σ T hT L e.toRingHom _ D y U w074208 (fun i => eT _ (hy i)) fun u hu => ⟨(hU u hu).1, fun i => eT _ ((hU u hu).2 i)⟩
  refine v578396 (pow_pos (two_pos.trans_le Φ.two) m) ((Fintype.card_fin m).trans_le (Nat.lt_pow_self Φ.two).le)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (w729032 fb _ (pow_ne_zero (Φ.δ ^ m) ((map_ne_zero e).2 w512593)) _ w824431 fun O h => ?_)
  obtain ⟨u, u1, w780697, w991243⟩ := hO (O.comap e.toRingHom) fun q =>
    ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact w589352 h q)
  obtain ⟨p1, p2⟩ := push Φ e b _ c (w a) m _ z η _ v O rfl w991243
  exact ⟨⟨u, u1⟩, fun i => p1 _ (w780697 i), p2⟩

section
variable {k Q ι : Type} [Field k] [Field Q] [Algebra k Q] {M : ℕ}
theorem v467982 [IsAlgClosed Q] (E : IntermediateField k Q) {I : Ideal (w387038 M Q)} {F : Fin (M + 1) → w387038 M Q} (w309973 : w673381 E I F)
    (pr : I.IsPrime) (hom : Hom I) {δ t : ℕ} (w169362 : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ I, bind₁ F P ∈ I)
    (G : Fin (M + 1) → Fin (M + 1) → w387038 M Q) (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧
      ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E) {J : Ideal (w387038 M E)}
    (w513829 : J = I.comap (MvPolynomial.map (algebraMap E Q))) : ∃ (F' : Fin (M + 1) → w387038 M E) (G' : Fin (M + 1) → Fin (M + 1) → w387038 M E),
      Hom J ∧ (∀ (L : Type) [Field L] [Algebra E L], (J.map (MvPolynomial.map (algebraMap E L))).IsPrime) ∧
      Algebra.trdeg E (w387038 M E ⧸ J) = Algebra.trdeg Q (w387038 M Q ⧸ I) ∧ (∀ j, (F' j).IsHomogeneous δ) ∧ (∀ P ∈ J, bind₁ F' P ∈ J) ∧
      v987712 (L := Q) F' = v987712 F ∧ (∀ i j, (G' i j).IsHomogeneous t) ∧ ∀ i, X i ^ (t + δ) - ∑ j, G' i j * F' j ∈ J := by
  choose F' hF using fun j => v768555 (K := E) (F j) fun α => ⟨⟨_, w309973.1 j α⟩, rfl⟩
  choose G' hG' using fun i j => v768555 (K := E) (G i j) fun α => ⟨⟨_, ((hG i).2 j).2 α⟩, rfl⟩
  have hh : ∀ {P : w387038 M E} {P' m}, MvPolynomial.map (algebraMap E Q) P = P' → P'.IsHomogeneous m → P.IsHomogeneous m :=
    fun e h => IsHomogeneous.of_map (algebraMap E Q).injective (by rw [e]; exact h)
  have d2 : J.map (MvPolynomial.map (algebraMap E Q)) = I := by rw [w513829]; exact w309973.2
  have w359042 : ∀ P, P ∈ J ↔ MvPolynomial.map (algebraMap E Q) P ∈ I := fun P => by rw [w513829, Ideal.mem_comap]
  have p2 : (J.map (MvPolynomial.map (algebraMap E Q))).IsPrime := by rw [d2]; exact pr
  refine ⟨F', G', fun P hP m => ?_, fun L _ _ => w281695 J p2, (w319817 J p2).trans (by rw [d2]), fun j => hh (hF j) (w169362 j),
    fun P hP => ?_, funext₂ fun x j => ?_, fun i j => hh (hG' i j) ((hG i).2 j).1, fun i => ?_⟩
  · have e : MvPolynomial.map (algebraMap E Q) (homogeneousComponent m P) =
        homogeneousComponent m (MvPolynomial.map (algebraMap E Q) P) := MvPolynomial.ext _ _ fun α => by
      simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp
    rw [w359042, e]; exact hom _ ((w359042 P).1 hP) m
  · rw [w359042, map_bind₁, _root_.funext hF]; exact maps _ ((w359042 P).1 hP)
  · change aeval x (F' j) = aeval x (F j)
    rw [← hF, aeval_map_algebraMap]
  · simpa only [w359042, map_sub, map_pow, map_X, map_sum, map_mul, hF, hG'] using (hG i).1
theorem w083519 [Algebra ℚ Q] (y : ι → Q) (T : Subfield Q) (h : ∀ i, y i ∈ T) : ∃ y' : ι → adjoin ℚ (Set.range y),
    algebraMap _ Q ∘ y' = y ∧ (∀ a, a ∈ Subfield.closure (Set.range y')) ∧ ∀ a : adjoin ℚ (Set.range y), algebraMap _ Q a ∈ T := by
  let y' : ι → adjoin ℚ (Set.range y) := fun p => ⟨y p, subset_adjoin _ _ ⟨p, rfl⟩⟩
  refine ⟨y', rfl, fun a => ?_, fun a => w750255 T (fun q => by simp) (Set.forall_mem_range.2 h) a.2⟩
  obtain ⟨a', h1, h2⟩ := w750255 (Ω := ℚ) (s := Set.range y) (a := a.1) ((Subfield.closure (Set.range y')).map (algebraMap _ Q))
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    (by rintro _ ⟨p, rfl⟩; exact ⟨y' p, Subfield.subset_closure ⟨p, rfl⟩, rfl⟩) a.2
  rwa [← show a' = a from Subtype.ext h2]
end
theorem v718188 (D : w704127 σ) (hom : ∀ j, (D.F j).IsHomogeneous D.δ) {H : ℝ≥0∞}
    (hb : ∀ x : Fin (D.M + 1) → σ.Q, x ∈ D.P → σ.w868153 x ≤ H) (ν : ℕ) {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) :
    (v987712 D.F)^[ν] x ≠ 0 ∧ σ.w868153 ((v987712 D.F)^[ν] x) ≤ H := by
  obtain ⟨c, hc⟩ : ∃ c : σ.Q, c • (v987712 D.F)^[ν] x ∈ D.P := by
    induction ν with
    | zero => exact ⟨1, by rw [one_smul]; exact hx⟩
    | succ ν ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', h⟩ := D.w006465 _ hc
      rw [v501751 hom, smul_smul, ← Function.iterate_succ_apply' (v987712 D.F)] at h
      exact ⟨_, h⟩
  exact ⟨right_ne_zero_of_smul hc.1, (σ.w056427 _ (left_ne_zero_of_smul hc.1)).ge.trans (hb _ hc)⟩

theorem w965560 : w773204 := by
  intro w457624 hb w600593 loc w301740 σ D
  obtain ⟨T, hT⟩ := w321975 σ
  obtain ⟨H, hH, hb⟩ := hb σ D
  obtain ⟨-, hom, cert⟩ := w457624 σ D.tov930451
  obtain ⟨t, G, hG⟩ := cert _ D.w309973
  obtain ⟨F, G', d1, d2, d3, w485701, w531433, ap, w644158, w933416⟩ := v467982 D.E D.w309973 D.prime D.hom hom D.maps G hG (J := D.J) rfl
  have w124289 : ∀ x ∈ D.P, ∀ i, x i = 1 → ∀ j, x j ∈ T := fun x hx i hi j =>
    (hT _).2 ⟨hx.2.2.1 j, ne_top_of_le_ne_top hH ((w684827 hi j).trans (hb x hx))⟩
  obtain ⟨y, w223984, y2, w252930⟩ := w083519 D.y.uncurry T fun p => w124289 _ (D.mem p.1).1 0 (D.mem p.1).2 p.2
  obtain ⟨s, b, top, w455305⟩ := w224850 (two_pos.trans_le D.two).ne' D.J F G' w485701 w644158 w933416 y y2
  obtain ⟨A, C₀, h0, h⟩ := v537254 w600593 loc w301740
    { s := s, M := D.M, κ := D.κ, δ := D.δ, b := b, top := top, reg := fun a => v675756 a ((hT _).1 (w252930 a)).1, two := D.two
      pos := D.pos, I := D.J, hom := d1, w281695 := d2, dim := d3.trans D.dim, F := F, w169362 := w485701, maps := w531433
      w455305 := fun L _ _ O x _ => w455305 L O x } T (fun a => (hT a).1) w252930 y (by rw [w223984, D.one]; exact one_ne_zero) hH
  refine ⟨A, C₀, h0, fun a m => ?_⟩
  obtain ⟨C, h1, h2⟩ := h a m
  refine ⟨C, h1, fun x hx hi => h2 x (fun i => (hi.1 i).2.elim (w124289 _ (hx i))) (fun i ν => ?_) hi⟩
  dsimp only
  rw [ap]
  exact v718188 D.tow704127 hom hb ν (hx i)

end
end w740347.w645496
