module
public import P.M32997
public import P.M35996
public import P.M91104
public import P.M99787

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065
open w351061 NumberField Module Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828.v879065 w439130.V.w214750.v518328
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : v294081 K L)

private theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

private theorem v939105 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z (z.A.mul_mem ha hb), w557432 z ha, w557432 z hb, ← map_mul]
  rfl

private theorem v854966 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z (z.A.add_mem ha hb), w557432 z ha, w557432 z hb, ← map_add]
  rfl

private theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, w557432 z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have w741467 : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, v854966 z w741467 hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem w722807 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have w557112 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := w557112 ▸ SetLike.coe_mem _
  rw [w557432 z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext w557112, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, w557432 z (h i j)]

private theorem v422543 {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := v939105 z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, w557432 z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section w991617

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : w854558 e y x) : w854558 e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem w803655 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : w854558 e y x) : w854558 e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have w990265 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [w990265, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem w001795 {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    w854558 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (v074912.w374720 y 0 0).2.2 0 (by simp)
  · simpa using (v074912.w374720 y 0 0).2.2 1 (by simp)

private theorem w117929 (E : w198150) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.w889322 e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => w968506 he (w001795 E.y (hD i))⟩

end w991617

section Linear

private theorem w314103 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : w937825 ℓ m Q) (E : τ → σ → F) {w336998 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, w336998 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : w937825 w336998 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem w262170 {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : w011663 N x ℓ f m) (E : τ → σ → F) {w336998 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, w336998 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    w011663 N x w336998 f m' :=
  ⟨fun v => w314103 (h.1 v) E hℓ hm, fun w => w314103 (h.2 w) E hℓ hm⟩

private theorem w687900 {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : w545283 E Λ f m) (I : τ → σ) : w545283 E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, w192077, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => w192077 (I a), fun φ a => hm φ (I a)⟩

private theorem w101943 {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have w579418 : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g w579418)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, w477261, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, w477261, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem w612293 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem w939395 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section w626514

private theorem w077611 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [w387988.w602686, w387988.w602686] at h1
  have hq' : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight₁_eq_log_max q
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = max (q.num.natAbs : ℝ) (q.den : ℝ) := Nat.cast_max _ _
  have hA : Real.log (max |(q.num : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, habs]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max le_rfl hden)
  have hB : Real.log (max |((q.den : ℤ) : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hden]
    exact Real.log_le_log (by linarith) (le_max_right _ _)
  linarith

private def w943650 (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem w297030 {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ w943650 N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem w757208 (N : ℕ) : v296260 (w943650 N) ≤ ((N + 1) * N : ℕ) := by
  unfold v296260
  have hq : ∀ q ∈ w943650 N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (w943650 N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ w943650 N, Real.log (q : ℕ) ≤ ∑ _q ∈ w943650 N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (w943650 N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end w626514

section w874488

private def w451582 (X : w289150) {g : ℕ} (hX : X.v074912 g) : w198150 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.v686540.indep hX }

private def w070366 (X : w289150) {g : ℕ} (hX : X.v074912 g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    w198150 :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.v686540.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem w320738 (X : w289150) {g : ℕ} (hX : X.v074912 g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.v686540.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem w216421 (X : w289150) {g : ℕ} (hX : X.v074912 g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (w320738 X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem w816364 (X : w289150) {g : ℕ} (hX : X.v074912 g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : v298554 X.K K₁ X.s) (hO : v607959 X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ w320738 X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end w874488

section Bounds

private theorem v005872 {G : ℕ → ℕ} (hG : w767388 G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have w702372 : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.v269580 g
  have w222408 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have w417284 : G g ≤ G^[1] g := le_rfl
  have w261492 : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.v904578 (by omega : 4 ≤ G^[2] g) (hG.up w702372 (by norm_num))
    exact hG.v904578 h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.v707039 hN1 w261492
    have a2 : (N + 1) * N ≤ G^[3] g := hG.v904578 a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.v904578 (hG.up w702372 (by norm_num)) a2
    have w747348 : n + N ≤ G^[2] g := hG.v707039 (hG.up w702372 (by norm_num)) hN1
    have w583709 : n + N + c ≤ G^[3] g := hG.v707039 w747348 (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.v707039 a3 (hG.v073861 w583709)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.v707039 s1 (hG.up w417284 (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.v904578 (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.v904578 (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.v904578 w222408 (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.v904578 w417284 (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.v904578 e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem w228978 {g n N γ L Gg w641763 W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + w641763 + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (w550566 : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + w641763 + Gg * (1 + S) ≤ J / (g + 1) := by
  have w513829 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) w550566
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have w456038 : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg w513829 hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + w641763 + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have w475049 : (n * m + w641763 + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have w303567 : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' w513829]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem w410714 : w085908 := by
  classical
  intro w696391 G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n w107538 B _ u w390116 hO hD hgen hcard hx hu hlj
    F _ _ z hz w663348 a b
  have hG : w767388 G := hL.1
  obtain ⟨hX, -, g', hg', w472424, -⟩ := id w390116
  have w562137 := Field.v686540.card_le hX
  have deep : ∀ k ≤ 96, X.w262278 G (G^[k] g) J := fun k hk =>
    w696391 G G' X g _ k J hG (hG.w016201 k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) w390116
  have w839725 : g ≤ G g := (hG.v269580 g).le
  have w633919 : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.w324033 (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := w070366 X hX K₁
  obtain ⟨w571516, w890316, -, -, -, -, -, w188932, -⟩ := hS
  have w103592 : ∀ {k : ℕ} (y : K₁), k ≤ 4 → w854558 (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (w968506 (hL.le le_rfl (by omega)) hy)
  have w006942 : w845992 (G g) Y z := fun y hy => hz y (w968506 (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have w946385 : ∀ c, E₁.w889322 (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    w117929 E₁ (𝒯.D c) (by have := hG.v269580 g; omega) (by simp only [E₁, w070366]; omega) (w816364 X hX 𝒯 hO c)
  have w635455 : ∀ c y, w854558 (G g) Y y → w854558 (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    w188932 E₁ (G g) (𝒯.D c) y (w946385 c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n w107538 B u hX hO hgen hcard hx hu hlj
  have w211845 : n' ≤ g := by omega
  obtain ⟨Φ, N, w595136, w729139, w614938, w120671, w354342⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, w937357⟩ := hF X (w943650 N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨w614938.1.trans (w633919 (by norm_num)), fun f hf => w968506 (w633919 (by norm_num)) (w614938.2 f hf)⟩ w120671
  let E₀ := w451582 X hX
  have w773159 : X.w131981 (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have w080042 : X.w131981 (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact w773159.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact w773159.2.2.2⟩
  have w090299 : ∀ c, E₀.w889322 (G g) fun i => X.D c (E₀.y i) := fun c =>
    w117929 E₀ (X.D c) (by have := hG.v269580 g; omega) (by simp only [E₀, w451582]; omega) (w216421 X hX c)
  have w702089 : ∀ f ∈ Φ, ∀ c, w854558 (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : w854558 (G g) E₀.y f := w614938.2 f hf
    have h2 := w188932 E₀ (G g) (X.D c) f (w090299 c) h1
    have h3 := (w571516 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (w571516 E₀ (G (G g)) _ _ h2 h3).2.1
  have w861585 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    w773159.2.2.2 f (w968506 (w633919 (by norm_num)) (w614938.2 f hf))
  have w306834 : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    w773159.2.2.2 _ (w968506 (hG.w324033 (by norm_num) le_rfl) (w702089 f hf c))
  have w029106 : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 w080042 φ (w968506 (w633919 (by norm_num)) (w614938.2 φ φ.2))).1 (w120671 φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => w663348 f (w861585 f hf)
  have w172296 : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact w663348 _ (w306834 f hf c)
  have w257856 : ∀ β k, w854558 (G g) Y (u' β k) := fun β k => w968506 w839725 ((hA β).2 k).2.1
  have w641409 : ∀ β k, w854558 (G g) Y (u' β k)⁻¹ := fun β k =>
    (w571516 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have w190548 : ∀ β l k, w854558 (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have w143579 : ∀ β, w854558 (G^[2] g) Y (A β).det := fun β =>
    (w890316 E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => w190548 β l k
  have w669399 : ∀ β, w854558 (G^[3] g) Y (A β).det⁻¹ := fun β => (w571516 E₁ _ _ _ (w143579 β) (w143579 β)).2.2.2.1
  let w063846 : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have w378312 : ∀ c l, w854558 (G^[2] g) Y (w063846 c l) := fun c l => w635455 c _ (w968506 w839725 (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := w101943 w063846 (w939395 hli)
  have hδ : w854558 (G^[3] g) Y (w063846.submatrix I₀ id).det :=
    (w890316 E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.w016201 2 g; omega)
      fun i j => w378312 _ _
  have w345261 : w854558 (G^[4] g) Y (w063846.submatrix I₀ id).det⁻¹ := (w571516 E₁ _ _ _ hδ hδ).2.2.2.1
  have w207513 : ∀ β l k, A β l k ∈ z.A := fun β l k => w103592 (k := 1) _ (by norm_num) (w190548 β l k)
  have w589125 : ∀ c l, w063846 c l ∈ z.A := fun c l => w103592 _ (by norm_num) (w378312 c l)
  let w094225 : Matrix (Fin X.s) (Fin n') F := w063846.map z.val
  have hDz : (w094225.submatrix I₀ id).det ≠ 0 := by
    have h := w722807 z (w063846.submatrix I₀ id) fun i j => w589125 _ _
    rw [show w094225.submatrix I₀ id = (w063846.submatrix I₀ id).map z.val from rfl, ← h]
    exact v422543 z hI₀ (w103592 _ (by norm_num) hδ) (w103592 _ le_rfl w345261)
  let w772004 : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : w772004.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := w772004 * w094225
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v w573381 =>
    w612293 hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact w573381))
  obtain ⟨I, hI⟩ := w101943 M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, w772004 (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have w573381 : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, w094225 c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, v082918 z _ _ fun l _ => z.A.mul_mem (w589125 c l) (w207513 β l k)]
      exact Finset.sum_congr rfl fun l _ => v939105 z (w589125 c l) (w207513 β l k)
    simp only [ℓ, M, w573381, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have w933301 : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, w722807 z (A β) (w207513 β)]
  have w100907 : ∀ β k, w011663 N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := w354342 F z w006942 (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => w172296 φ φ.2 c
    rw [hf, hm] at hx'
    refine w262170 hx' (fun i c => w772004 (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, w289150.row, w772004, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z w006942 a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (w943650 N)
    (v296260 (w943650 N) + J / ((G^[4] g : ℕ) + 1)) w595136 hI
    (fun β => ⟨v422543 z (hA β).1 (w103592 _ (by norm_num) (w143579 β)) (w103592 _ (by norm_num) (w669399 β)),
      fun k => v422543 z ((hA β).2 k).1 (w103592 (k := 1) _ (by norm_num) (w257856 β k))
        (w103592 (k := 1) _ (by norm_num) (w641409 β k)), (w933301 β).symm⟩)
    w029106 (w297030 w595136) (w687900 w937357 I) w100907 a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [w663348 _ (X.mem.1 k)]
            have := w472424.2 k
            nlinarith [w077611 (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨w659460, w256362, w043570⟩ := v005872 hG w211845 w729139 w614938.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.w324033 le_rfl hg').trans (hL.2 g')
  have w546108 : 0 < G' g' := by have := hG.w877084 99 g; omega
  have key := w228978 w659460 (w256362.trans hW) (w043570.trans hW) w472424.1 w546108 (w757208 N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w456038 := mul_le_mul_of_nonneg_left key hd
  have w475049 : (finrank ℚ F : ℝ) * (n' * (v296260 (w943650 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (v296260 (w943650 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end w439130.V.w214750.v879065
