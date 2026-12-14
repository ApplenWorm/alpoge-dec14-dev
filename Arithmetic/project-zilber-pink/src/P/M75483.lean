import Mathlib
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix w063846
open Top (w559729)
open w692049 (w793557)
open w380013 (w871026 w036862)


theorem w649466 {n : ℕ} {ι : Type} (v : ι → w295602 n ℚ) (w573381 : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at w573381 ⊢
  intro s g hg i hi
  by_contra w713276
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact w713276 ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (w573381 s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem w492128 {n : ℕ} (A : w427199 n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem w563743 {n : ℕ} (δ : w427199 n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : w295602 n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have w432456 : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at w432456
    rw [w432456.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, w333658, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, w333658, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem w712587 {n : ℕ} (δ : w427199 n ℚ) {b : ℂ} {z : w295602 n ℂ} (w333658 : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have w462571 : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have w000881 : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, w462571, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (w427199 n ℂ)) r = (r : ℂ) • (1 : w427199 n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := w000881 (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact w333658 (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem w163479 {n : ℕ} (δ : w427199 n ℚ) (v : w295602 n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem w827061 {n : ℕ} (δ : w427199 n ℚ) (𝔱 : w508236 n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (w795580 : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : w295602 n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : w295602 n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : w295602 n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (w295602 n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (w295602 n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have w157992 : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with w528665
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, w333658, hz⟩ := w563743 δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (w157992 b z).2 hz⟩, by simpa using w333658⟩
  have w112245 : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : w295602 n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    w649466 _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set w467740 := Submodule.span ℂ (Set.range w) with w361159
  have hSp : Module.finrank ℂ w467740 = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have w346695 : w467740 ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, w157992, one_smul, hw]
    simp only
    rw [w163479, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have w725415 : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := w492128 A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have w244577 := w112245 (R.erase 1) (Finset.erase_subset 1 R)
  have w208688 : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono w346695
  constructor
  · intro b hb z z' w333658 hz hz'
    have w457901 : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (w712587 δ w333658 hz)⟩
    have w399561 : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := w112245 ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) w457901
      have h5 := Finset.card_erase_add_one w457901
      omega
    have w860464 : Module.finrank ℂ (E b) = 1 := le_antisymm w399561 (hpos b (Finset.mem_of_mem_erase w457901))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (w157992 b z).2 hz⟩ : E b) (by simpa using w333658)).1 w860464
      ⟨z', (w157992 b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have w400209 : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : w467740 = E 1 := Submodule.eq_of_le_of_finrank_le w346695 (by rw [hSp]; exact w400209)
    have w922698 : z ∈ E 1 := (w157992 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at w922698
    refine Submodule.span_mono ?_ w922698
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem w160968 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] (x y : w295602 n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem w494474 {n : ℕ} (L : w148367 n) (b a : w295602 n ℚ) :
    ad L ℝ (w729349 b) *ᵥ w729349 a = w729349 (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [w729349, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem w871311 {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (hm : w871026 D 𝔱 x) {z : w295602 D.n ℝ} (hz : z ∈ w398963 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (w729349 b) *ᵥ w729349 a = 0 := fun a ha b hb => by
    rw [w494474, (hm.2 a).1 ha b hb]; ext; simp [w729349]
  have w938564 : ∀ a ∈ 𝔱, ∀ y ∈ w398963 𝔱, ad D.L ℝ y *ᵥ w729349 a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(w160968 D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(w160968 D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have w586911 : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ w729349 a = 0 := fun a ha => w938564 a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact w586911 a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem w217867 {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (hm : w871026 D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.v804134 x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : w398963 (D.v804134 x) ≤ w398963 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have w557215 : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : w398963 (D.v804134 x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨w922698, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := w871311 hm (hrs w922698)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, w557215.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold w063846.sd w063846.w457948
  rw [hbot, finrank_bot, Nat.zero_div]

theorem w793189 {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (hm : w871026 D 𝔱 x) {δ : w427199 D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    w933418.v159054 δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ w729349 a = w729349 (δ *ᵥ a) := by ext i; simp [w729349, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem w592089 {ν : AbsoluteValue ℂ ℝ} (w173738 : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => w173738.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have w918091 : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [w918091] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero w918091, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := w173738.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem w229965 {p : ℕ} (v : w793557 p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.w173738.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have w917482 : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.w173738 ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm w917482 ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem w725208 {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open w692049 (w277309)

theorem w768441 {p : ℕ} {v : w793557 p} {k : w559729} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.w173738 _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra w713276
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm w713276)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem w095879 (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem w796120 {n : ℕ} (A : w427199 n ℝ) (v : w295602 n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ v337716 v = v337716 (A *ᵥ v) := by
  ext i; simp [v337716, Matrix.mulVec, dotProduct]

theorem w547914 {n : ℕ} (L : w148367 n) (x : w295602 n ℝ) :
    ad L ℂ (v337716 x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, v337716, Matrix.sum_apply]

theorem w754021 {n : ℕ} (L : w148367 n) (a : w295602 n ℚ) :
    ad L ℝ (w729349 a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, w729349, Matrix.sum_apply]

theorem w762306 {n : ℕ} (δ : w427199 n ℚ) :
    w933418.v083616 δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [w933418.v083616]

theorem w233916 {n : ℕ} (B : w427199 n ℤ) (v : w295602 n ℤ) : w277309 B *ᵥ w684624 v = w684624 (B *ᵥ v) := by
  ext i; simp [w277309, w684624, Matrix.mulVec, dotProduct]

theorem w858452 {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (hm : w871026 D 𝔱 x) {δ : w427199 D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [w754021]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(w160968 D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(w160968 D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem w926661 {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} (hm : w871026 D 𝔱 x) {δ₀ : w427199 D.n ℚ} (hs : v405171 D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, w933418.v083616 δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨w725063, -, hfix⟩, -, hsep, w795580⟩ := hs
  have hL := w827061 δ₀ 𝔱 hfix hsep w795580
  have hI : ∀ z, ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = Complex.I • (ad D.L ℂ (v337716 x) *ᵥ z) := fun z => by
    rw [(w160968 D.L ℂ (v337716 x) (v337716 x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : w933418.v083616 δ₀ * ad D.L ℂ (v337716 x) = ad D.L ℂ (v337716 x) * w933418.v083616 δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (w858452 hm w725063.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [w547914, w762306]; exact h2
  have w427030 : ad D.L ℂ (v337716 x) ^ 3 = -ad D.L ℂ (v337716 x) := by
    have w557215 : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix w557215.1
    rw [map_pow, map_neg] at h2
    rw [w547914]; exact h2
  have h1 : ∀ z, w933418.v083616 δ₀ *ᵥ z = z → ad D.L ℂ (v337716 x) *ᵥ z = 0 := fun z hz => by
    have w217862 := hL.2 z hz
    clear hz
    induction w217862 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (v337716 x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = v337716 (w729349 a) := by ext; simp [v337716, w729349]
      rw [e, w547914, w796120, w871311 hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [v337716]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : w295602 D.n ℂ, z ≠ 0 → w933418.v083616 δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (v337716 x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z w333658 hz
    set A := ad D.L ℂ (v337716 x) with hA
    have w279884 : w933418.v083616 δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) w333658 hz w279884
    have w694113 : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [w694113, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have w977972 : A ^ 3 *ᵥ z = (-l) • z := by rw [w427030, Matrix.neg_mulVec, hl, neg_smul]
    have w491648 : l * l * l = -l := smul_left_injective ℂ w333658 (h3.symm.trans w977972)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination w491648
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with w911673 | w911673
        · exact ⟨1, by push_cast; linear_combination w911673⟩
        · exact ⟨-1, by push_cast; linear_combination w911673⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have w264725 : ∀ b : ℂ, ∃ k : ℤ, ∀ z, w933418.v083616 δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (v337716 x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : w295602 D.n ℂ, z₀ ≠ 0 ∧ w933418.v083616 δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, w124958⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ w124958
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ w124958 hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases w333658 : z = 0
        · simp [w333658]
        · exact absurd ⟨z, w333658, hz⟩ hex
  choose wt hwt using w264725
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem w574266 (D : w063846) : w933418.w940399 D D 1 1 := by
  have h1 : (1 : w427199 D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem w212487 : w357193 := by
  intro w103511 w623111 w594507 w394431 w809515 S w570654 D w829616
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := w570654 D w829616
  obtain ⟨c₁, -, hF⟩ := w809515 D (S.C D) g w829616
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨w725063, w557112, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 w557112
  have hX : x ∈ D.X := hm.1.1
  have w592256 : w933418.v159054 δ₀ x = x := w793189 hm hfix
  have w148330 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := w725063.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := w592256
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have w490991 : D.Hom D δ₀⁻¹ :=
    (w594507 D x hX δ₀⁻¹ w148330 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, w223204⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have w098827 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := w725208 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose w396367 w195663 w963263 using w098827
  obtain ⟨P, hP, w513159⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ w022064 δ₀, ∀ b' ∈ w022064 δ₀, w396367 (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, w396367 (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => w195663 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => w396367 (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, w396367 (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw w015246 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have w419551 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have w353008 : c + c₁ + 1 < q := by
    by_contra hle
    exact w419551 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have w578897 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (w022064 δ₀)) ha)⟩
  have w175387 : w.σ ζ = ζ := w768441 w578897 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, w135836⟩ := hE q w (by omega) hw.1 w175387
  have w644548 := hF q e w135836 (by omega)
  have w064394 : w799124 e x δ₀ := by
    obtain ⟨wt, hwt⟩ := w926661 hm hs
    refine ⟨e.cm x hX (w217867 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (w419551 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, w725063, δ₀⁻¹, w490991, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨w095879 _ (w223204 i j).1, w095879 _ (w223204 j i).2⟩⟩, w592256, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (w022064 δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (w022064 δ₀))
          (IntermediateField.subset_adjoin ℚ (w022064 δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases w917417 : b = b'
    · rw [w917417]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have w558696 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub w558696).isAlgebraic.inv.isIntegral
      have h1 := w592089 e.v.w173738 (w963263 _ hint)
      have h2 := w229965 e.v (w419551 _ ((w513159 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 w917417)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, w119781⟩, hαx, w075391, w784412⟩ := w644548 x δ₀ w064394 x u w015246
  refine ⟨α, ⟨w119781.2.1, ?_, ?_⟩, w075391, fun z k a w333658 w579332 hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := w119781
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, w424745⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : w295602 D.n ℤ, w684624 a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (w095879 _ (w424745 i))
    have w225853 : ad D.L ℝ x *ᵥ w729349 (w684624 a') = 0 := by
      rw [ha']; exact w871311 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := w103511 D (S.C D) e.v.σ x u w015246 a' w225853
    suffices hs' : α *ᵥ w684624 a' = w684624 a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra w713276
    have hr : (α *ᵥ w684624 a') i - w684624 a' i ≠ 0 := sub_ne_zero.2 w713276
    have hs0 : ((α *ᵥ w684624 a') i - w684624 a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, w350856⟩ : ∃ r : ℚ, r = (α *ᵥ w684624 a') i - w684624 a' i := ⟨_, rfl⟩
    rw [← w350856] at hs0
    obtain ⟨M, w357003⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have w646646 : 0 < M := by rw [w357003]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (w357003 ▸ h))))
    obtain ⟨w403562, A, hA⟩ := w075391 M w646646 hMq
    obtain ⟨K1, hK1⟩ := hT M i w646646
    have e1 := congrFun (congrArg (· *ᵥ w684624 a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, w233916, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have w184215 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ w403562 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ w403562 * K1) := by
      rw [w350856]
      have h0 : w684624 a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : w684624 (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : w684624 (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ w403562 * w184215
    have w512847 : ((q : ℤ) ^ w403562 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ w403562 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ w403562 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ w403562 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have w672845 : M ∣ q ^ w403562 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ w512847.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have w694830 : M ∣ r.num.natAbs := (hMq.pow_right w403562).dvd_of_dvd_mul_left w672845
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) w694830
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have w911673 : r.num.natAbs < M := by rw [w357003]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 w911673)
  · exact w784412 1 1 (Nat.coprime_one_left q) (w574266 D)
      (by show (1 : w427199 D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a w333658 w579332 (by rw [Matrix.one_mul]; exact hza)

end w581521.w851932
