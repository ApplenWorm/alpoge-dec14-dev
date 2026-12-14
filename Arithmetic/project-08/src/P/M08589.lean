module

public import P.M22951

@[expose] public section

namespace w387988.w018204

open Matrix MulAction

open scoped MatrixGroups Classical

section w903308

variable {F : Type*} [Field F]

noncomputable def w743334 (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def w304217 (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma w746384 (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    w743334 A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w743334, trace_fin_two] <;> field_simp <;> ring

lemma w007529 (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (w743334 A).trace = 0 := by
  rw [w746384 h2, trace_fin_two_of]
  ring

lemma w679116 (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + w743334 A := by
  simp [w743334]

lemma w207664 (A : Matrix (Fin 2) (Fin 2) F) :
    A * w743334 A = w743334 A * A := by
  simp [w743334, mul_sub, sub_mul]

lemma w939019 {J : Matrix (Fin 2) (Fin 2) F} (w513829 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at w513829
  have w206190 : J 1 1 = -J 0 0 := by linear_combination w513829
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, w206190] <;> ring

lemma w062820 (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : w304217 A) (w513829 : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • w743334 A := by
  rw [trace_fin_two] at w513829
  have w206190 : J 1 1 = -J 0 0 := by linear_combination w513829
  have w614099 := congrFun (congrFun hc 0) 0
  have w704676 := congrFun (congrFun hc 0) 1
  have w931234 := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, w206190] at w614099 w704676 w931234
  rw [w746384 h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w206190] <;> field_simp <;>
      (first
        | linear_combination w704676
        | linear_combination -w704676
        | linear_combination w614099)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w206190] <;> field_simp <;>
      (first
        | linear_combination w931234
        | linear_combination -w931234
        | linear_combination w614099
        | linear_combination -w614099)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w206190] <;> field_simp <;>
      (first
        | linear_combination w931234
        | linear_combination -w931234
        | linear_combination w704676
        | linear_combination -w704676
        | ring)

end w903308


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma w991264 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma w860091 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma w495537 {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma w472150 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : w304217 g.1 := by
  by_contra h
  simp only [w304217, not_or, not_not] at h
  obtain ⟨w254759, w754179, hd⟩ := h
  apply hg
  refine w495537 (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w254759, w754179, hd]

lemma w621292 {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
    (k : ℕ) : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + T) ^ (k + 1) =
      s ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (((k + 1 : ℕ) : ZMod p) * s ^ k) • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hT, smul_zero, add_zero]
    push_cast
    module

lemma w758485 (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (w839725 : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (w743334 g.1).det ≠ 0 := by
  have h2 := w991264 hp
  intro w557112
  set T := w743334 g.1 with w954161
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [w939019 (w007529 h2 _), w557112]
    simp
  have w404670 : T ≠ 0 := by
    intro h0
    apply hg
    refine w495537 s ?_
    rw [w679116 g.1, ← w954161, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have w462571 := w621292 (s := s) hT k
  rw [← w679116, ← hk] at w462571
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at w462571
  have w592256 := congrArg Matrix.trace w462571
  rw [trace_add, trace_smul, trace_smul, w007529 h2, trace_one] at w592256
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at w592256
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (w592256.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at w462571
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact w462571.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (w462571 | w462571) | w462571
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at w462571
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, w839725⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact w462571.trans hdvd
  · exact pow_ne_zero k hs0 w462571
  · exact w404670 w462571

noncomputable scoped instance w686412 : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma w137924 (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have w713276 : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have w354342 : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, w354342, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar w713276).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section w071360

variable {p : ℕ} [Fact p.Prime]

noncomputable def w308827 (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma w226870 (g : GL (Fin 2) (ZMod p)) :
    (w308827 p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def w127529 (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (w308827 p h).1 * J = J * (w308827 p h).1

abbrev w875754 (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // w127529 G J}

lemma w972492 {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (w513829 : w127529 G J) (g : G) :
    w127529 G ((w308827 p g).1 * J * (w308827 p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, w512847, hc⟩ := w513829
  set A := w308827 p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply w512847
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (w308827 p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (w308827 p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (w308827 p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (w875754 G) where
  smul g J := ⟨(w308827 p g).1 * J.1 * (w308827 p g)⁻¹.1, w972492 J.2 g⟩
  one_smul J := Subtype.ext (by
    change (w308827 p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (w308827 p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (w308827 p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (w308827 p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (w308827 p g).1 * ((w308827 p h).1 * J.1 * (w308827 p h)⁻¹.1) * (w308827 p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma w444404 {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : w875754 G) :
    (g • J).1 = (w308827 p g).1 * J.1 * (w308827 p g)⁻¹.1 := rfl

lemma w142661 {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : w875754 G) :
    g • J = J ↔ (w308827 p g).1 * J.1 = J.1 * (w308827 p g).1 := by
  have hAB : (w308827 p g).1 * (w308827 p g)⁻¹.1 = 1 := (w308827 p g).mul_inv
  have hBA : (w308827 p g)⁻¹.1 * (w308827 p g).1 = 1 := (w308827 p g).inv_mul
  rw [Subtype.ext_iff, w444404]
  constructor
  · intro h
    calc (w308827 p g).1 * J.1 = (w308827 p g).1 * J.1 * (w308827 p g)⁻¹.1 * (w308827 p g).1 := by
          rw [mul_assoc _ (w308827 p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (w308827 p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma w720766 {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (w513829 : w127529 G J) : w127529 G (-J) := by
  obtain ⟨h1, h2, h, hG, w512847, hc⟩ := w513829
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, w512847,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end w071360

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma w181341 (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (w991264 hp)
  rwa [map_ofNat] at this

lemma w834142 (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (w743334 g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      w743334 (w308827 p g).1 := by
  rw [w746384 (w991264 hp), w746384 (w181341 hp),
    w226870]
  ext i j
  have w708707 : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, w708707]

lemma w890486 {g : GL (Fin 2) (ZMod p)} (hg : w304217 g.1) :
    w304217 (w308827 p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [w304217, w226870, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma w668046 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ w127529 G (c • w743334 (w308827 p h).1) ∧
      ∀ J : w875754 G, h • J = J ↔ (J.1 = c • w743334 (w308827 p h).1 ∨
        J.1 = -(c • w743334 (w308827 p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (w743334 (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := w758485 hp hG h.2 hh
  obtain ⟨c, hc⟩ := w137924 hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := w743334 (w308827 p h).1 with hT
  have h2 := w181341 hp
  have w145087 : T.trace = 0 := w007529 h2 _
  have w105281 : T.det = φ D := by
    rw [hT, ← w834142 hp, hD, RingHom.map_det]
    rfl
  have w414016 : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [w939019 w145087, w105281]
  have w208071 : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have w643909 : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ w208071]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at w643909
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, w414016, smul_smul]
  have hcomm : (w308827 p h).1 * T = T * (w308827 p h).1 := w207664 _
  have w937357 : w127529 G (c • T) :=
    ⟨by rw [hsq, w643909, one_smul], by rw [trace_smul, w145087, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, w937357, fun J => ?_⟩
  rw [w142661]
  constructor
  · intro w513829
    obtain ⟨c', hc'⟩ := w062820 h2
      (w890486 (w472150 hh)) J.2.2.1 w513829
    have w303204 := J.2.1
    rw [hc', hsq] at w303204
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun w303204 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr w208071) (e1.trans w643909.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (w513829 | w513829) <;> rw [w513829]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma w304526 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (w875754 G) h) = 2 := by
  obtain ⟨c, hc0, w937357, hfix⟩ := w668046 hp hG h hh
  set P : w875754 G := ⟨_, w937357⟩ with hP
  set Q : w875754 G := ⟨_, w720766 w937357⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • w743334 (w308827 p h).1 = -(c • w743334 (w308827 p h).1) :=
      congrArg Subtype.val e
    have h0 : c • w743334 (w308827 p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • w743334 (w308827 p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (w181341 hp)
    have h1 := w937357.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have w181343 : fixedBy (w875754 G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, w181343, Set.ncard_pair hPQ]

lemma w250282 (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : w875754 G) :
    g • J = J := by
  rw [w142661]
  obtain ⟨a, ha⟩ := w860091 hg
  have w428092 : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [w226870, w428092, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end w387988.w018204
