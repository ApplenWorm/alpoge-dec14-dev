module
public import P.M45383
public import P.M48751

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix w439130.V.w618655
open Fintype (card)

private theorem w318012 {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.w131981 a X L k)
    (hL : L ≤ L₁) (hc : L₁ + w353121 a k₁ ≤ L + w353121 a k) : 𝒢.w131981 a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (w920146 (by have := h.2.2.1; omega) le_rfl (w666759 hc) hs)⟩

private theorem w595092 (r a : ℕ) : a ≤ w314825 r a := by
  unfold w314825
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem w136259 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section w803025
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem w238688 (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 

private theorem w921724 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact w238688 w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact w238688 w hw y
      _ = w m := one_mul _
  exact le_antisymm (w238688 w hw m) (h4.trans h5)

private theorem w868500 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := w921724 w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem w695907 [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := w868500 w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := w868500 w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have w190203 : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ w190203]
  simp

end w803025

private theorem w489776 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)
    (hz : w439130.V.w214750.v547350 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (v767216 z)
  refine ⟨hi, ?_⟩
  have := v939105 z hx hi
  rw [mul_inv_cancel₀ hx0, v511997] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem w221808 {K F : Type} [Field K] [Field F] [CharZero F] (z : w439130.V.v294081 K F)
    (hz : w439130.V.w214750.v547350 z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have w672845 : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [v245946]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := w489776 z hz hd w672845
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [v939105 z hn hi, hiv, v245946, v245946]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem w236585 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)
    (hz : w439130.V.w214750.v547350 z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (w557112 : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set w961900 : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with w091560
  have hsub : w961900.map z.A.subtype = M := by ext i j; rfl
  have w402477 : w961900.map z.φ = M.map z.val := by
    ext i j; exact (v013988 z ⟨M i j, hM i j⟩).symm
  have w152692 : z.φ w961900.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (w961900.map z.φ).det ≠ 0 by rw [w402477]; exact w557112)
  have w041014 : (w961900.det : K) ∈ z.A := w961900.det.2
  have w672845 : z.val (w961900.det : K) ≠ 0 := by rw [v013988]; exact w152692
  obtain ⟨hi, -⟩ := w489776 z hz w041014 w672845
  have w579870 : (w961900.det : K) ≠ 0 := by intro h; apply w672845; rw [h]; exact v767216 z
  have hunit : IsUnit w961900.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(w961900.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ w579870]
  have hmul : w961900 * w961900⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (w961900⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (w961900⁻¹).map z.φ = 1 := by
    rw [← w402477, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (w961900⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (w961900⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (w961900⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [v013988]

theorem w832349 : w781183 := by
  intro w686387 w842139 w064394 _ w241891 w755951 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ w181343 f _ hfU _ w577065
  obtain ⟨hb2, -, w262821, w272338, hbasis, hγ, hy, w293047, -, w083319, -, -⟩ := w181343
  unfold Germ.w852824
  intro w C w661122 w202979 q hq hqa hw hwq ρ hρ hfe
  have w861954 : 𝒢.s ≤ a' := w262821.1
  have w437825 : a' ≤ L := w262821.2.1
  have hX : 2 ≤ X := w262821.2.2.1
  set w582664 := w314825 r a with w718680
  have w776202 : w582664 ≤ w582664 ^ 2 := Nat.le_self_pow (by norm_num) w582664
  have w988971 : a ≤ a' := (w595092 r a).trans (w776202.trans hb2)
  have hbq : w582664 < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have w674706 : ∀ i j, 𝒢.w799124 X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have w070823 : ∀ i j, 𝒢.w799124 X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have w903376 : w353121 a' 1 ≤ w353121 a' 2 := w220571 a' (by norm_num)
  have w480103 : 2 * w353121 a' 2 ≤ w353121 a' 3 := w415844 a' 2
  have w935069 : w353121 a' 3 ≤ w353121 a' 6 := w220571 a' (by norm_num)
  have c0 : w353121 a' 0 = 1 := by simp [w353121]
  have w623169 : 0 < w353121 a' 1 := w216371 a' 1
  have w794042 : 𝒢.w131981 a' X L 2 := w318012 𝒢 w262821 le_rfl (by omega)
  have w713220 : 𝒢.w131981 a' X (L + w353121 a' 1) 2 := w318012 𝒢 w262821 (by omega) (by omega)
  have w255847 : 𝒢.w131981 a' X (L + w353121 a' 1) 0 := w318012 𝒢 w262821 (by omega) (by rw [c0]; omega)
  have w028323 : 𝒢.w131981 a' X L 3 := w318012 𝒢 w262821 le_rfl (by omega)
  have w892859 : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (w272338.2 l).1.1
  have w041178 : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (w272338.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have w319229 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((w064394 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) w794042 (w272338.2 l).1 (w674706 i)).1
  have w182325 : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((w064394 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) w794042 (w272338.2 l).1 (w070823 i)).1
  have w893029 : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((w064394 F 𝒢 a' X (L + w353121 a' 1)).2.2.2.2.2.1 (f l) (u i) w713220 (hfU.2 l).1
      (fun j => 𝒢.w781718 (by omega) le_rfl (by omega) (w070823 i j))).1
  have w867506 : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (w221808 𝒢.z hz c).1
  have w893072 : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (w221808 𝒢.z hz c).2
  have w833242 : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    w489776 𝒢.z hz (w892859 l) (w041178 l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    w489776 𝒢.z hz (hfA l) (hfv l)
  have w004919 : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have w190203 : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have w694965 : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, w686614, hO⟩ := w755951 𝒢.K F 𝒢.z w582664 q (q * ρ) w hz hq hbq hw hwq w694965
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have w143556 : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, w341762⟩ := w686387 𝒢.K d
  choose v' hv' using fun i => w686387 𝒢.K (v i)
  have w939600 : ∀ k, 𝒢.w799124 X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (w272338.2 (I k)).1
  have w776505 : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact w293047 k
  choose w234395 w797787 using w776505
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := w136259 a'
    omega
  have w740289 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, v992012 w582664 P →
      w439130.w966260.w930355.v721114 X (size L) P := by
    intro P hP
    have w374072 : w582664 ≤ size L := (w776202.trans hb2).trans (w437825.trans (v986156 L))
    refine ⟨hP.1.trans w374072, ?_⟩
    calc w439130.w966260.w930355.w526300 P ≤ 2 ^ w582664 := hP.2
      _ ≤ X ^ w582664 := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) w374072
  have w550723 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, v992012 w582664 P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (w064394 F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P w861954 w437825 hX hcard
      w939600 (w740289 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have w961853 := ((w064394 F 𝒢 a' X (L + w353121 a' 1)).2.2.2.2.1 _ w255847 hreg).1 h0
    have w107972 : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval w234395 P : ℚ) : F) := by
      rw [(w921950 𝒢.z _ (fun k => (w939600 k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ w234395 := by
        ext k; simp [w797787 k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply w234395 (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval w234395 P ≠ 0 := by
      intro h; apply w961853; rw [w107972, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := w695907 w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [w107972]; exact he)).1
  have w207256 : 0 ≤ w q := by positivity
  have w945698 : ∀ l, 𝒲.w623087 ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have w281079 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [w143556]
      have := v082918 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (w867506 _) (w893029 b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [v939105 𝒢.z (w867506 _) (w893029 b l), w893072]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem w281079.1 (hfi l).1
    have w304552 : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (w867506 _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem w004919 w304552
    have w247319 : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (w661122 l - ρ * e) := by
      rw [v939105 𝒢.z w004919 w304552, v009364, v701206 𝒢.z hm1 (w867506 _), v939105 𝒢.z w281079.1 (hfi l).1,
        w281079.2, (hfi l).2, w893072]
      simp only [w661122, Matrix.vecMul, dotProduct, Germ.w581994, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, w247319, map_mul]
      calc w q * w (w661122 l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have w029106 : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, v767216]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, w341762]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := w577065 v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) w550723 w945698
  have w510228 : 𝒢.v810589 X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => w674706 i j⟩
  have w033726 : r ≤ a' := by omega
  have hUt : 𝒢.v502187 a' X L (ξ ∘ I) := ⟨by simpa using w033726, fun k => w272338.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := w241891 F 𝒢 a' X L (Fin r) (ξ ∘ I) v w028323 hUt w510228 w083319
  have w068060 := hP₀.2.2.1
  have w409201 : LinearIndependent F (𝒢.w581994 v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* w544777 (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.w581994 v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.w581994, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, w544777, Matrix.of_apply, Germ.w581994,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero w068060 h0) i
  obtain ⟨J, w624415, w918492⟩ := w842139 F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.w581994 v ξ) w041178 w409201
  set w310518 : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with w939007
  have w193587 : ∀ i l, w310518 i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (w319229 i l) (w833242 l).1
  have w181700 : ∀ i l, 𝒢.z.val (w310518 i l) = 𝒢.w581994 v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [w939007, Matrix.of_apply]
    rw [v939105 𝒢.z (w319229 i l) (w833242 l).1, (w833242 l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := w310518.submatrix id J with hM
  have w091560 : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => w193587 i (J k)
  have w237362 : M.map 𝒢.z.val = w544777 (fun l => 𝒢.z.val (ξ l)) (𝒢.w581994 v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, w544777, Matrix.of_apply]
    exact w181700 i (J k)
  have w356343 : (M.map 𝒢.z.val).det ≠ 0 := w237362 ▸ w624415
  obtain ⟨w910883, w177815⟩ := w236585 𝒢.z hz M w091560 w356343
  have w433328 : M.det ≠ 0 := by
    intro h
    have := (w722807 𝒢.z M w091560).2
    rw [h, v767216] at this
    exact w356343 this.symm
  have w344452 : IsUnit M.det := isUnit_iff_ne_zero.mpr w433328
  have w670132 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [w143556]
    have := v082918 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (w867506 _) (w182325 b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [v939105 𝒢.z (w867506 _) (w182325 b l), w893072]
  have w906454 : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (w670132 l).1 (w833242 l).1
  choose w333150 w765200 using fun l => w686614 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((w333150 (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * w310518 i l with hG
  set w536022 : Matrix (Fin r) ι 𝒢.K := M⁻¹ * w310518 with w194011
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (w867506 _) (𝒢.z.A.mul_mem w004919 (w906454 _))
  have w122280 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (w910883 k i)
  have w091380 : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem w004919 (w906454 l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (w122280 i) (w193587 i l))
  have w631487 : ∀ k l, w536022 k l ∈ 𝒢.z.A := fun k l => by
    rw [w194011, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (w910883 k i) (w193587 i l)
  have w606045 : ∀ k l, 𝒢.z.val (w536022 k l) =
      ((w544777 (fun l => 𝒢.z.val (ξ l)) (𝒢.w581994 v ξ) J)⁻¹ * 𝒢.w581994 v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := v082918 𝒢.z Finset.univ (fun i => M⁻¹ k i * w310518 i l)
      (fun i _ => 𝒢.z.A.mul_mem (w910883 k i) (w193587 i l))
    rw [w194011, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← w237362, ← w177815]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [v939105 𝒢.z (w910883 k i) (w193587 i l), w181700, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (w536022 k l) ∈ O := fun k l =>
    ((hO _ (w631487 k l)).1).mp (by rw [w606045]; exact w918492 k l)
  have w550440 : w310518 = M * w536022 := by
    rw [w194011, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ w344452, Matrix.one_mul]
  have w004699 : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ w344452, Matrix.vecMul_one]
  have w852667 : ∀ k, G (J k) = ((w333150 (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * w310518 i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, w004699, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have w405861 : ∀ l, 𝒢.z.val (G l) = q * w202979 C' l := by
    intro l
    have hs := v082918 𝒢.z Finset.univ (fun i => c₀ i * w310518 i l)
      (fun i _ => 𝒢.z.A.mul_mem (w122280 i) (w193587 i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.w581994 v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [v854966 𝒢.z (𝒢.z.A.mul_mem w004919 (w906454 l)) hs.1, v939105 𝒢.z w004919 (w906454 l), v009364,
        v939105 𝒢.z (w670132 l).1 (w833242 l).1, (w833242 l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [v939105 𝒢.z (w122280 i) (w193587 i l), w181700]
    rw [e1, (w670132 l).2]
    simp only [w202979, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.w581994, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have w447626 : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply w041178 l; rw [h, v767216]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have w005232 : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (w447626 l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have w241063 : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (w310518 i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', w341762, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [w939007, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have w244700 : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (w310518 i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (w310518 i l) := by
    intro l
    rw [w241063, w244700]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have w779513 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = w310518 i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), w852667 k, map_ratCast, ← w765200 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (w310518 i l) = ∑ k, η (J k) * ι' (w536022 k l) := by
    intro l
    have h1 : ∀ i, w310518 i l = ∑ k, M i k * w536022 k l := fun i => by
      rw [w550440, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← w779513, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have w137697 : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (w536022 k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have w387345 : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (w536022 k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (w536022 k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (w536022 k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (w005232 (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (w536022 k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (w536022 k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (w005232 l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← w405861 l, (hO _ (w091380 l)).1, w137697 l]
    exact O.add_mem _ _ (𝒲.integral _ (w005232 l).1) (O.mem_of_valuation_le_one _ (w387345 l).le)
  · intro e he
    have hch := ((hO (ξ l) (w892859 l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (w091380 l) (w867506 _)
    have w291978 : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (w202979 C' l - ρ * e) := by
      rw [v701206 𝒢.z (w091380 l) (w867506 _), w405861, w893072]
      push_cast
      ring
    rw [← w291978, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, w137697 l]
    simpa using w387345 l

end w439130.V.w121505
