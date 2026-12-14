module
public import P.M31523

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

private lemma w920146 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : v721114 X b P) : v721114 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma w874242 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : w353121 a k ≤ w353121 a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma w767099 (a : ℕ) : w353121 a 3 + w353121 a 2 ≤ w353121 a 5 := by
  unfold w353121
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma w594278 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.w131981 a X L k) (ha : a ≤ L') (hle : L' + w353121 a k' ≤ L + w353121 a k) : 𝒢.w131981 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (w920146 (by have := h.2.2.1; omega) (w666759 hle) hS)⟩

private lemma v767216 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [w439130.V.v294081.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma v511997 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [w439130.V.v294081.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma w059444 {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def w175707 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma w353247 {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ w175707 col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, w175707, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma w017968 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : w175707 col x (col t) = x t := by
  unfold w175707
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma w984309 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : w175707 col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma w789775 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    w175707 col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact w017968 hcol _ t
  · rw [w984309 col _ hl, hz l hl]

private lemma w196662 {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, w477261, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, w477261, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have w382661 : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp w382661)).ne_zero

private lemma w137417 {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (w151872 : Fin m → k)
    (hc : B.submatrix id I *ᵥ w151872 = -fun r => B r l₀) (w557112 : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    w151872 i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ w151872) = (B.submatrix id I).det • w151872 := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma w768207 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ w495671 B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem w243695 : w695003 := by
  intro w064394 w149453 hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 w110581 hF hΨ hH heq w713276
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have w073567 : a ≤ L := hR.2.1
  have hc : L + w353121 a 3 + w353121 a 2 ≤ L + w353121 a 5 := by have := w767099 a; omega
  have w840424 : 𝒢.w131981 a X L 4 :=
    w594278 hR w073567 (by have := w874242 a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.w131981 a X (L + w353121 a 3) 2 := w594278 hR (by omega) hc
  obtain ⟨w982066, m, ℓ, hlen, w300391, hind, w330226⟩ := hIB 𝒢 a X L j κ ν v Ψ w840424 hν w110581.le hF hΨ
  obtain ⟨w692818, w009039, -⟩ := w149453 ℚ 𝒢 a X (L + w353121 a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.w799124 X L' f → 𝒢.w799124 X L'' f :=
    fun {L' L''} f h1 h2 => (w064394 ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have w724196 := (w064394 ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have w579418 : 𝒢.w799124 X (L + w353121 a 1) 0 := by
    simpa using w724196 0 hR.1 w073567 hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [w526300]⟩
  have w313712 : 𝒢.w799124 X (L + w353121 a 1) 1 := by
    simpa using w724196 1 hR.1 w073567 hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [w526300] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + w353121 a 1 ≤ L + w353121 a 3 := by have := w874242 a (show 1 ≤ 3 by norm_num); omega
  have w147580 : L + w353121 a 1 ≤ L + w353121 a 5 := by have := w874242 a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => w415962 v (ℓ i) (Ψ l)
  have w445707 : ∀ i l, 𝒢.w799124 X (L + w353121 a 3) (R i l) := fun i l => w982066 (ℓ i) (hlen i).le l
  let w829812 : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have w337502 : Submodule.span ℚ (Set.range w829812.row) = 𝒢.w796810 v Ψ j := w330226
  have w770857 : LinearIndependent ℚ w829812.row := hind
  have w753226 : Module.finrank ℚ (𝒢.w796810 v Ψ j) = m := by
    rw [← w337502, finrank_span_eq_card w770857, Fintype.card_fin]
  have w542348 : Submodule.span 𝒢.K (Set.range R.row) = w221518 v Ψ j := w300391
  obtain ⟨m', B, w222065, w148938, w081617⟩ := hH
  obtain rfl : m = m' := by rw [← w753226, ← w148938, finrank_span_eq_card w222065, Fintype.card_fin]
  obtain ⟨I, w664885, w965598⟩ := w196662 B w222065
  have w930122 : m < card ν := by
    have := Submodule.finrank_lt w713276
    rwa [w753226, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (w664885 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have w538484 : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have w848519 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have w015760 : ∀ r t, 𝒢.w799124 X (L + w353121 a 3) (M r t) := by
    rintro (_ | k) t
    · rw [w848519]
      split_ifs
      · exact hmono _ h13 w313712
      · exact hmono _ h13 w579418
    · exact w445707 k (col t)
  have w654637 : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, w636655, w678074⟩ := w009039 (Option (Fin m)) M w654637 w015760
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have w725153 : ∀ k t, N (some k) t = w829812 k (col t) := fun _ _ => rfl
  have w638214 : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [w848519]
    split_ifs
    · exact v511997 𝒢
    · exact v767216 𝒢
  have w576170 : ∀ x : ν → ℚ, (∀ k, w829812 k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine w059444 (u := w829812.row) hx ?_
    rw [w337502, ← w148938]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr w965598))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, w638214] using this
      have hsome : ∀ k, ∑ i, w829812 k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, w725153, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ w175707 I (fun i => x (some i)) = 0 :=
        w576170 _ fun k => by rw [w353247]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [w353247] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have w590399 : IsUnit M.det := by
    by_contra w557112
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M w557112
    have h1 : N⁻¹ = 0 := by
      rw [← w678074, h0]
      ext r t
      simp [v767216]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have w432643 : M * M⁻¹ = 1 := mul_nonsing_inv M w590399
  let y : ν → 𝒢.K := w175707 col fun t => M⁻¹ t none
  let c : ν → ℚ := w175707 col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, w017968 hcol]
      rw [← w678074]
      rfl
    · simp only [y, c, w984309 col _ hl, v767216]
  have w163894 : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [w353247]
    have := congr_fun (congr_fun w432643 (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun w432643 none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [w848519, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (w017968 hcol _ none).trans this
  have w068737 : ∀ k, w829812 k ⬝ᵥ c = 0 := by
    intro k
    rw [w353247]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [w638214, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (w017968 hcol _ none).trans this
  have w343187 : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [w542348]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := w059444 (u := R.row) w163894 w343187
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have w864265 : ∀ r l, 𝒢.w799124 X (L + w353121 a 3) (S r l) := by
      rintro (_ | k') l
      · exact w982066 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact w445707 k' l
    have w970961 : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.w796810 v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← w337502]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← w337502]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← w692818 _ _ S hν w864265, rank_eq_finrank_span_row, w970961, w753226]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← w692818 _ _ R hν w445707, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card w770857).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have w197245 : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have w333658 : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, w984309 col _ hl, map_zero]
    have w990023 : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have w184270 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := w059444 w163894 (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [w163894 k, map_zero]
      have w860464 : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - w860464
    have w271948 : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr w590399)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, w848519, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact w990023
      · have := w184270 k
        rw [← w789775 hcol z w333658, w353247] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun w271948 t
    · exact w333658 l hl
  have w319710 : ∀ l, 𝒢.w799124 X (L + w353121 a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from w017968 hcol _ t]
      exact hmono _ hc (w636655 t none)
    · rw [show y l = 0 from w984309 col _ hl]
      exact hmono _ w147580 w579418
  have w767044 : 0 ≤ h := (logHeight_nonneg _).trans w081617
  have w906234 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := w576170 c w068737 r
    rw [← w789775 hcol c (fun l hl => w984309 col _ hl), w353247,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have w774704 : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact w767044
      · change logHeight₁ (c (I i)) ≤ h
        rw [w137417 B I l₀ _ w906234 w965598 i]
        exact (w768207 B I _).trans w081617
    · rw [show c l = 0 from w984309 col _ hl, logHeight₁_zero]
      exact w767044
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨w319710 l, w774704 l, fun i => w197245 i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end w439130.V.w121505
