module
public import P.M67838
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix Height w439130.V.w618655 w439130.V.w564828 w439130.V.w121505.w997786
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w557432 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [v294081.val, hx]

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]; exact z.φ.map_zero

private theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]; exact z.φ.map_one

private theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩

private theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

private theorem v245946 (n : ℤ) : z.val (n : K) = n := by
  rw [w557432 z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n

private theorem v082918 {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v767216 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      v854966 z (hx i) (z.A.sum_mem fun j _ => hx j), ih]

private theorem v122144 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [v767216]
  have h := v939105 z hx hx'
  rw [mul_inv_cancel₀ h0, v511997] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem w722807 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (w557432 z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [w557432 z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1

private theorem w910200 {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values

section w991617
variable {σ : Type}

private theorem w879164 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    w526300 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w879164 (MvPolynomial.support_add (p := P) (q := Q)),
    w879164 (Finset.subset_union_left (s₂ := Q.support)),
    w879164 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

private theorem w856059 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    w526300 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, w526300 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w526300]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

private theorem w878130 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) ≤ c.natAbs := by
  classical
  rw [w879164 (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp

private theorem w899586 {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    v721114 X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (w856059 _ _).trans ((Finset.sum_le_sum fun i _ => w878130 _ _).trans hc)

private theorem w522951 {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]

private theorem w136259 (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem w680102 (n : ℕ) : n + n ≤ size n := by
  exact (w136259 n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem w586986 {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (w680102 L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _

private theorem w390449 (a : ℕ) : w353121 a 3 + 3 * w353121 a 1 + 1 ≤ w353121 a 4 := by
  simp only [w353121]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end w991617

section Laws
variable {𝒢 : Germ ℚ}

private theorem w594278 {a X L k L' k' : ℕ} (h : 𝒢.w131981 a X L k) (ha : a ≤ L')
    (hle : L' + w353121 a k' ≤ L + w353121 a k) : 𝒢.w131981 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H w152520 hS => hH H w152520 ⟨hS.1.trans (w666759 hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (w666759 hle)

private theorem w800318 (w333706 : w311652) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.w131981 a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.w799124 X L (y l))
    (hP : v721114 X (size L) P) : 𝒢.w799124 X (L + w353121 a 1) (aeval y P) :=
  (w333706 ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP

private theorem w781289 (w333706 : w311652) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.w131981 a X L 0)
    (hf : 𝒢.w799124 X L f) :
    𝒢.w799124 X (L + w353121 a 1) f⁻¹ :=
  w781718 (by have := hr.2.2.1; omega) le_rfl (by have := w859535 a 1; omega)
    ((w333706 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2

private theorem v422543 (w333706 : w311652) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.w131981 a X L 0)
    (hf : 𝒢.w799124 X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((w333706 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws

private theorem w354011 {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (w713276 : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine w713276 (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have w619250 : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have w168018 : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have w826553 : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, w619250]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have w463900 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at w463900
  push_cast
  linarith

section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}

private theorem w284491 {I : κ → ι}
    (hI : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra w713276
  exact hI (det_zero_of_column_eq w713276 fun k => by simp [w544777, hij])

private theorem w887413 (w333706 : w311652) (hDF : w017817) (hr : 𝒢.w131981 a X L 4)
    (hf : 𝒢.v502187 a X L f) (w573381 : 𝒢.v810589 X L v) (hg : ∀ i, 𝒢.w799124 X L (g i)) (I : κ → ι)
    (hI : (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.w799124 X (L + w353121 a 3 + w353121 a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, w563317 (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (w284491 hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have w455385 : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have w713276 : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact v767216 _)
  have w367731 : 𝒢.w131981 a X L 2 :=
    w594278 hr hr.2.1 (by have := w220571 a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((w333706 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) w367731 (hf.2 l).1 fun i => w573381.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have w344011 : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (w455385 _)
  have w573474 : M.map 𝒢.z.val = w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, w544777, Germ.w581994, Function.comp_apply,
      div_eq_mul_inv]
    rw [v939105 _ (hvf b _) (w455385 _), v122144 _ (hmem _) (w455385 _)]
  have w513829 : w693344 v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (w722807 𝒢.z M w344011).2
    rw [show M.det = w693344 v (f ∘ I) from rfl, h0, v767216, w573474] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (w594278 hr hr.2.1 (by have := w220571 a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ w573381 w513829
  obtain ⟨w267102, w081837, -, -, w637352, -⟩ := hP
  have w551916 : P * M = 1 := by
    ext i k
    have h := w637352 i k
    simp only [Function.comp_apply, w910200, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [w713276]
  have w432594 : M * P = 1 := mul_eq_one_comm.mp w551916
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (w136259 a)
    have hL : L ≤ L + w353121 a 3 := Nat.le_add_right _ _
    have h := w800318 w333706 (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (w594278 hr (hr.2.1.trans hL) (by have := w390449 a; rw [w231645]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact w267102 i b
        | inr b => exact w781718 (by omega) le_rfl hL (hg b))
      (w899586 _ _ _ (w366709 _) ?_)
    · rw [w522951] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (w586986 (hr.2.1.trans hL) hX))
  · funext i
    have w388452 : P.map 𝒢.z.val = (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I)⁻¹ := w081837
    rw [← w388452]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [v082918 _ _ _ fun b => 𝒢.z.A.mul_mem (w267102 i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => v939105 _ (w267102 i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, w432594, one_mulVec]) j
    simpa [w563317, M, Matrix.mulVec, dotProduct, mul_comm] using h

omit [DecidableEq κ] in
private theorem w984389 (w333706 : w311652) {R : ℕ} (hr : 𝒢.w131981 a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.w799124 X (L + w353121 a 3 + w353121 a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (w713276 : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.w799124 X (L + w353121 a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := w390449 a
  have h1 := w859535 a 1
  set L₂ := L + w353121 a 3 + w353121 a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := w781289 w333706 (w594278 hr ha (by rw [w231645]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.w799124 X (L₂ + w353121 a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact w781718 (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : v721114 X (size (L₂ + w353121 a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine w899586 _ _ _ (w366709 _) ?_
    refine le_trans ?_ (w586986 (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := w800318 w333706
    (w594278 hr (ha.trans (Nat.le_add_right _ _)) (by rw [w231645]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [w522951] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨w781718 (by omega) le_rfl (by omega) hreg,
    v422543 w333706 (w594278 hr (ha.trans (by omega)) (by rw [w231645]; omega)) hreg w713276, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [v082918 _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v939105 _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), v245946,
    v939105 _ (hm i) hinv.1, v122144 _ (hm l) hinv.1]
end Frame

theorem w406738 : w049129 := by
  intro w333706 hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf w573381 hg hH
  classical
  have key : ∀ I : κ → ι, (w544777 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.w799124 X (L + w353121 a 3 + w353121 a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (w544777 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, w563317 (f ∘ I) γ (v i) = g i :=
    fun I hI => w887413 w333706 hDF hr hf w573381 hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (w544777 x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (w544777 x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let w075181 : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (w544777 x V t.1).det ≠ 0 ∧ w075181 t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.w799124 X (L + w353121 a 4) (w075181 t.1) ∧ 𝒢.z.val (w075181 t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (w075181 t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, w713276⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (w284491 hI).trans hf.1
    simp only [w075181, hΓ I hI] at w713276 ⊢
    obtain ⟨hreg, w107972, w365541⟩ :=
      w984389 w333706 hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) w713276
    refine ⟨hreg, w107972, ?_⟩
    rw [w365541] at w107972 ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (w354011 (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) w107972).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => w075181 ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => w781718 (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := w390449 a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : w075181 (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [w075181, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]

end w439130.V.w121505
