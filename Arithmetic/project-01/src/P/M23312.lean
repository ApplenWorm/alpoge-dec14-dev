module
public import P.M67838
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w232270
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem w764538 {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : w950587 x V U G) (hG : G' ≤ G) : w950587 x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace w461584

theorem w629212 {K F : Type} [Field K] [Field F] (z : v294081 K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [v294081.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem w910200 {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem w697099 (w333706 : w311652) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (w997786.w181630 w333706 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [w910200, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem w777301 (w333706 : w311652) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.w131981 a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.w799124 X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.w799124 X L (w c (𝒢.T i))) :
    𝒢.w581994 w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.w581994 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((w333706 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (w997786.w836189 w333706 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(w333706 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [w910200]
    simp [Derivation.smul_apply]
  simp only [Germ.w581994, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact w629212 _ _ _ (fun i => (hw c i).1) hDf

theorem w894269 (w333706 : w311652) (w257914 : w573378) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.w131981 a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.v810589 X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := w697099 w333706 hw.1
  have hrank := (w257914 ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem w929647 {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem w357789 {a L : ℕ} (hL : 0 < L) : L + w353121 a 2 ≤ w353121 a 9 * L := by
  have w353514 : w353121 a 9 = w353121 a 2 * w353121 a 7 := w997786.w609903 a 2 7
  have h7 : 7 ≤ w353121 a 7 := w997786.w904306 a 7
  have h2 : 1 ≤ w353121 a 2 := w997786.w859535 a 2
  rw [w353514]
  generalize w353121 a 2 = c2 at h2 ⊢
  generalize w353121 a 7 = w548892 at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem w484117 (w932139 : w702182) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : w950587 x W U G) :
    w950587 x (Matrix.fromRows (w217348 ι) W) U G := by
  classical
  exact w932139.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (w217348 ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, w217348]) (by simp) (by simp) h

end w461584

open w461584 in
theorem w751421 (w842046 : v477383) (w091380 : w232116) (w932139 : w702182) (w333706 : w311652) (w257914 : w573378)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.w262278 a X L (w353121 a 9 * L) J) (hF : 𝒢.w972198 a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.w979768 f v u G) : ¬ w950587 (𝒢.z.val ∘ f) (w217348 ι) (𝒢.w581994 v f) (2 * J) := by
  classical
  intro w169087
  obtain ⟨w397415, w623903, w109318, -⟩ := hF
  obtain ⟨hs, w073567, w262360, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using w109318.2
  have w351796 := (w333706 ℚ 𝒢 a X L).2.2.2.2.2.2 (w353121 a 9 * L) J hD
  have hL' : L ≤ w353121 a 9 * L := Nat.le_mul_of_pos_left L (w997786.w216371 a 9)
  have w004267 : 9 ≤ w353121 a 9 := w997786.w904306 a 9
  have hL2 : 2 ≤ w353121 a 9 * L := by nlinarith
  have w619423 : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (w353121 a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (w929647 hL2)
    have w751008 : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (w353121 a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have w463900 : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (w353121 a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (w353121 a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (w353121 a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left w463900.le hpos
      _ ≤ J := w351796.1
  have w513829 : 0 ≤ J := le_trans (by positivity) w619423
  have hk : L + w353121 a 2 ≤ w353121 a 9 * L := w357789 w262360
  have w043364 : 𝒢.w131981 a X L 2 := (w351796.2 a L 0 hs w073567 w262360).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.v810589 X L fun c => Sum.elim v u (e c) := w997786.w736362 w109318.1 e e.injective
  have hrows := w777301 w333706 (by omega) w043364 (fun l => (w397415.1.2 l).1) hw.2
  have hunit := w894269 w333706 w257914 w043364 hw
  set w403459 := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with w606045
  have w214026 : LinearIndependent ℚ (𝒢.w581994 (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at w623903
    have w800749 : Function.Injective w403459.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact w800749 (w623903 h)
  have hsub : (Matrix.fromRows (𝒢.w581994 v f) (𝒢.w581994 u f)).submatrix e id =
      𝒢.w581994 (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.w581994, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (w397415.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have w701420 : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (w217348 ι) (𝒢.w581994 v f)) (𝒢.w581994 u f)).row := by
    convert w214026.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.w581994]
    · simp [σ, Germ.w581994]
  have w081924 := w091380 ι Empty (Fin r) β (𝒢.z.val ∘ f) (w217348 ι) (𝒢.w581994 v f) (𝒢.w581994 u f) G (2 * J) hx w701420
    (w484117 w932139 hQ) w169087
  have w619306 : 𝒢.v185676 X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact w997786.w736362 (w997786.w836189 w333706 𝒢 (by omega)) _ (Equiv.injective _)
  refine w842046 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD w397415 w619306 (fun i => i.elim) w623903 ?_
  refine w932139.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (w217348 ι)
    (Matrix.fromRows (𝒢.w581994 v f) (𝒢.w581994 u f)) (w217348 ι) (𝒢.w581994 𝒢.D f) 0 0 w403459⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det w403459 hunit).ne_zero w081924
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have w157548 : J / a ≤ J := div_le_self w513829 (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem w752503 (hPL : v131027.w110534) (w482950 : w638648) (w842139 : w357287) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : w943029 x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (w544777 x V I).det ≠ 0 ∧ ∀ i, w440787 w (((w544777 x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := w842139 ℚ ι κ (v131027.v485645 w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : w403795 w 1 x ((w544777 x V I)⁻¹ i ᵥ* V) := by
    refine ((w482950 ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem w091278 (hFH : w919668) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (w378092 : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : w943029 x V (Real.exp (-Λ)) θ) (hng : ¬ w950587 x (w217348 ι) V (2 * J)) (I : Fin r → ι)
    (hI : (w544777 x V I).det ≠ 0) : logHeight ((w544777 x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have w513829 : 0 ≤ J := le_trans (by positivity) hr
  have hS' : w943029 x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le w513829 (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end w439130.V.w121505.w232270
