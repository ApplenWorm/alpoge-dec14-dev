module
public import P.M95409

@[expose] public section

noncomputable section
namespace w387988.w897473.w251721
open w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma w106311 : ht (0 : F) = 0 ∧ ht (1 : F) = 0 := by
  constructor <;> refine le_antisymm ?_ (w324144 _)
  · simpa using w422196 (F := F) 0
  · simpa using w422196 (F := F) 1

omit [NumberField F] in
lemma w077542 {R : Type*} [CommRing R] (Q : R → Prop) (f g : R[X]) (m n : ℕ)
    (hf : ∀ k, Q (f.coeff k)) (hg : ∀ k, Q (g.coeff k)) (h0 : Q 0) (i j : Fin (m + n)) :
    Q (f.sylvester g m n i j) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · exact h0
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact h0

lemma w178773 {A B : F[X][X]} {a b : ℕ} {E₁ E₂ : ℝ} (hA : w027929 A a)
    (hB : w027929 B b) (hA' : ∀ i j, ht ((A.coeff i).coeff j) ≤ E₁)
    (hB' : ∀ i j, ht ((B.coeff i).coeff j) ≤ E₂) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    w027929 (A * B) (a + b) ∧
      ∀ i j, ht (((A * B).coeff i).coeff j) ≤ 2 * ((a + b + 1 : ℕ) : ℝ) ^ 2 * (1 + E₁ + E₂) := by
  refine ⟨w093034 hA hB, fun i j => ?_⟩
  have hN1 : (1 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpos : 0 ≤ 2 * ((a + b + 1 : ℕ) : ℝ) ^ 2 * (1 + E₁ + E₂) := by positivity
  by_cases hij : i ≤ a + b ∧ j ≤ a + b
  · rw [w473615]
    have h := w813945 (Finset.HasAntidiagonal.antidiagonal i)
      (Finset.HasAntidiagonal.antidiagonal j)
      (fun x z => (A.coeff x.1).coeff z.1 * (B.coeff x.2).coeff z.2) (h := E₁ + E₂) hN1
      (by rw [Finset.Nat.card_antidiagonal]; exact_mod_cast (by omega : i + 1 ≤ a + b + 1))
      (by rw [Finset.Nat.card_antidiagonal]; exact_mod_cast (by omega : j + 1 ≤ a + b + 1))
      (fun x _ z _ => (w060849 _ _).trans (add_le_add (hA' _ _) (hB' _ _))) (by linarith)
    refine h.trans ?_
    set N : ℝ := ((a + b + 1 : ℕ) : ℝ)
    have w463900 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have e1 : N * Real.log N ≤ N * N := mul_le_mul_of_nonneg_left w463900 (by linarith)
    have e2 : 0 ≤ N * N * (E₁ + E₂) := by positivity
    nlinarith
  · have hz : ((A * B).coeff i).coeff j = 0 := by
      have hd := w093034 hA hB
      rcases not_and_or.mp hij with hi | hj
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd.1 (not_le.mp hi)), coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd.2 i) (not_le.mp hj))
    rw [hz, w840184]; exact hpos

lemma w416753 {ι : Type*} (s : Finset ι) (f : ι → F[X][X]) {d D : ℕ} {E : ℝ}
    (hd : ∀ i, w027929 (f i) d) (hE : ∀ i k l, ht (((f i).coeff k).coeff l) ≤ E) (h0 : 0 ≤ E)
    (hD : s.card * d ≤ D) :
    w027929 (∏ i ∈ s, f i) (s.card * d) ∧
      ∀ k l, ht (((∏ i ∈ s, f i).coeff k).coeff l) ≤ (4 * ((D : ℝ) + 1) ^ 2) ^ s.card * (1 + E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨by simp, fun i => ?_⟩, fun k l => ?_⟩
    · rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
    · rw [Finset.prod_empty, coeff_one]
      have h1 : ht (1 : F) = 0 := w106311.2
      have h2 : ht (0 : F) = 0 := w106311.1
      split_ifs
      · rw [coeff_one]; split_ifs <;> simp [h1, h2] <;> linarith
      · simp [h2]; linarith
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hD ⊢
    have hD' : s.card * d ≤ D := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hD
    obtain ⟨ih1, ih2⟩ := ih hD'
    rw [Finset.prod_insert ha]
    set x := (4 * ((D : ℝ) + 1) ^ 2) ^ s.card
    have hx : (1 : ℝ) ≤ x :=
      one_le_pow₀ (by nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    have hm := w178773 (hd a) ih1 (hE a) ih2 h0 (by positivity)
    refine ⟨(show d + s.card * d = (s.card + 1) * d by ring) ▸ hm.1, fun k l => (hm.2 k l).trans ?_⟩
    have w058356 : ((d + s.card * d + 1 : ℕ) : ℝ) ≤ D + 1 := by
      have : d + s.card * d ≤ D := by rw [Nat.succ_mul] at hD; omega
      exact_mod_cast Nat.add_le_add_right this 1
    rw [pow_succ]
    have w400209 : 0 ≤ 1 + E := by linarith
    have h2 : 1 + E + x * (1 + E) ≤ 2 * x * (1 + E) := by nlinarith
    have hsq : ((d + s.card * d + 1 : ℕ) : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) w058356 2
    calc 2 * ((d + s.card * d + 1 : ℕ) : ℝ) ^ 2 * (1 + E + x * (1 + E))
        ≤ 2 * ((D : ℝ) + 1) ^ 2 * (2 * x * (1 + E)) := by gcongr
      _ = x * (4 * ((D : ℝ) + 1) ^ 2) * (1 + E) := by ring

lemma w209112 {N : ℕ} (M : Matrix (Fin N) (Fin N) F[X][X]) {d : ℕ} {E : ℝ}
    (hd : ∀ i j, w027929 (M i j) d) (hE : ∀ i j k l, ht (((M i j).coeff k).coeff l) ≤ E)
    (h0 : 0 ≤ E) :
    w027929 M.det (N * d) ∧ ∀ k l, ht ((M.det.coeff k).coeff l) ≤
      2 * N.factorial * (4 * (((N * d : ℕ) : ℝ) + 1) ^ 2) ^ N * (1 + E) := by
  classical
  have w220495 : ∀ σ : Equiv.Perm (Fin N), w027929 (∏ i, M (σ i) i) (N * d) ∧
      ∀ k l, ht (((∏ i, M (σ i) i).coeff k).coeff l) ≤
        (4 * (((N * d : ℕ) : ℝ) + 1) ^ 2) ^ N * (1 + E) :=
    fun σ => by
      simpa using w416753 Finset.univ (fun i => M (σ i) i) (D := N * d)
        (fun i => hd _ _) (fun i k l => hE _ _ k l) h0 (by simp)
  have w997474 : ∀ σ : Equiv.Perm (Fin N), ∀ p : F[X][X],
      Equiv.Perm.sign σ • p = p ∨ Equiv.Perm.sign σ • p = -p := by
    intro σ p; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have w795580 : ∀ σ : Equiv.Perm (Fin N),
      w027929 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) (N * d) := by
    intro σ
    rcases w997474 σ (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact (w220495 σ).1
    · exact ⟨by rw [natDegree_neg]; exact (w220495 σ).1.1,
        fun i => by rw [coeff_neg, natDegree_neg]; exact (w220495 σ).1.2 i⟩
  rw [Matrix.det_apply]
  refine ⟨⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => (w795580 σ).1, fun i => ?_⟩, fun k l => ?_⟩
  · rw [finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ fun σ _ => (w795580 σ).2 i
  · rw [finsetSum_coeff, finsetSum_coeff]
    refine (w803003 _ _).trans ?_
    set x := (4 * (((N * d : ℕ) : ℝ) + 1) ^ 2) ^ N
    have hx : (1 : ℝ) ≤ x :=
      one_le_pow₀ (by nlinarith [(Nat.cast_nonneg (N * d) : (0 : ℝ) ≤ ((N * d : ℕ) : ℝ))])
    have w144707 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
        ht (((Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff k).coeff l) ≤ x * (1 + E) := by
      intro σ _
      rcases w997474 σ (∏ i, M (σ i) i) with h | h <;> rw [h]
      · exact (w220495 σ).2 k l
      · rw [coeff_neg, coeff_neg, w392037]; exact (w220495 σ).2 k l
    have hsum := Finset.sum_le_sum w144707
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have w463900 : Real.log (N.factorial : ℝ) ≤ N.factorial := Real.log_le_self (by positivity)
    have hf : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    have w400209 : 0 ≤ 1 + E := by linarith
    nlinarith [mul_le_mul hf hx zero_le_one (by positivity : (0:ℝ) ≤ N.factorial)]

lemma w810593 (hG : w767388 G) {N g : ℕ} (hg : 1 ≤ g) (hN : N ≤ 2 * g) :
    N * g ≤ G^[3] g ∧ 2 * N.factorial * (4 * (N * g + 1) ^ 2) ^ N ≤ G^[3] g := by
  have hb : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  have hsq : ∀ b, (b + 2) * (b + 2) ≤ G b := fun b => by
    rw [← pow_two]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  have w570746 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h3 : G^[3] g = G (G (G g)) := rfl
  set u := G g with hu
  set w := G u with hw
  have hw1 := hsq u
  have w354342 : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
  have w762611 : N * g ≤ 2 * g * g := Nat.mul_le_mul_right g hN
  have hA : 2 * (N * g + 1) ≤ (g + 2) ^ 3 := by rw [w354342]; nlinarith
  have w020695 : 2 * (N * g + 1) ≤ u := hA.trans w570746
  have hX : 4 * (N * g + 1) ^ 2 ≤ w := by
    have e : 4 * (N * g + 1) ^ 2 = (2 * (N * g + 1)) * (2 * (N * g + 1)) := by ring
    rw [e]
    exact (Nat.mul_le_mul w020695 w020695).trans ((Nat.mul_le_mul (by omega) (by omega)).trans hw1)
  have huw : u ≤ w := hb u
  have w226332 : N ≤ w := by nlinarith
  have hE : 2 * N.factorial * (4 * (N * g + 1) ^ 2) ^ N ≤ w ^ (2 * N + 1) := by
    have h1 : N.factorial ≤ w ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left w226332 N)
    have h2 : (4 * (N * g + 1) ^ 2) ^ N ≤ w ^ N := Nat.pow_le_pow_left hX N
    have w258490 : 2 ≤ w := by nlinarith
    calc 2 * N.factorial * (4 * (N * g + 1) ^ 2) ^ N ≤ w * w ^ N * w ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul w258490 h1) h2
      _ = w ^ (2 * N + 1) := by ring
  have w628369 : 2 * N + 1 ≤ w + 2 := by nlinarith
  have hwG : w ^ (2 * N + 1) ≤ G w :=
    ((Nat.pow_le_pow_left (Nat.le_add_right w 2) _).trans
      (Nat.pow_le_pow_right (by omega) w628369)).trans (hG.2 w)
  rw [h3]
  exact ⟨(by nlinarith : N * g ≤ w).trans (hb w), hE.trans hwG⟩

lemma w857715 {c : F[X]} {d : ℕ} {h : ℝ} (hc : c.natDegree ≤ d)
    (hh : ∀ j, ht (c.coeff j) ≤ h) (h0 : 0 ≤ h) : w841495 (c.map (C : F →+* F[X])) d h := by
  refine ⟨⟨natDegree_map_le.trans hc, fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_map]; simp
  · rw [coeff_map, coeff_C]
    split_ifs
    · exact hh i
    · rw [w840184]; exact h0

lemma w855876 {A : F[X][X]} {B : F[X]} {g : ℕ} {H : ℝ}
    (hA : w027929 A g) (w259668 : B.natDegree ≤ g) (w318764 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H)
    (w081617 : ∀ j, ht (B.coeff j) ≤ H) (hH : 0 ≤ H) (hg : 1 ≤ g) (k : ℕ) :
    w841495 ((C (B.map (C : F →+* F[X]) * C X) - A.map (mapRingHom (C : F →+* F[X]))).coeff k)
      g H := by
  have hz : ht (0 : F) = 0 := w840184
  have hm := w857715 (hA.2 k) (w318764 k) hH
  rw [coeff_sub, coeff_C, coeff_map, coe_mapRingHom]
  refine ⟨⟨(natDegree_sub_le _ _).trans (max_le ?_ hm.1.1), fun i => ?_⟩, fun i l => ?_⟩
  · split_ifs
    · exact (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans w259668)
    · simp
  · rw [coeff_sub]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hm.1.2 i))
    split_ifs
    · rw [coeff_mul_C, coeff_map]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans hg)
    · simp
  · rw [coeff_sub, coeff_sub]
    by_cases hl : l = 0
    · have : (((if k = 0 then B.map (C : F →+* F[X]) * C X else 0) : F[X][X]).coeff i).coeff l
          = 0 := by
        split_ifs
        · rw [coeff_mul_C, coeff_map, coeff_C_mul_X, if_neg (by omega)]
        · simp
      rw [this, zero_sub, w392037]
      exact hm.2 i l
    · have hm0 : (((A.coeff k).map (C : F →+* F[X])).coeff i).coeff l = 0 := by
        rw [coeff_map, coeff_C, if_neg hl]
      rw [hm0, sub_zero]
      split_ifs
      · rw [coeff_mul_C, coeff_map, coeff_C_mul_X]
        split_ifs
        · exact w081617 i
        · rw [hz]; exact hH
      · simp [hz, hH]
lemma w076773 (hG : w767388 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : w887255 P t y) (hP : w027929 P g) (w550723 : v319926 P ≤ H) {a : K} (ha : v208099 F t y g H a)
    (w592256 : Transcendental F a) :
    ∃ Ψ : F[X][X], Ψ ≠ 0 ∧ w841495 Ψ (G^[3] g) (G^[3] g * (1 + H)) ∧ w588340 a t Ψ = 0 := by
  classical
  obtain ⟨A, B, hB0, hA, w259668, w318764, w081617, he⟩ := ha
  have hH : 0 ≤ H := (w189626 P 0 0).1.trans w550723
  have hg : 1 ≤ g := le_trans hM.natDegree_pos hP.1
  set P' : (F[X][X])[X] := P.map (mapRingHom (C : F →+* F[X])) with hP'
  set e : F[X][X] := B.map (C : F →+* F[X]) * C X with w681963
  set W : (F[X][X])[X] := C e - A.map (mapRingHom (C : F →+* F[X])) with hW
  have w679872 : Function.Injective (mapRingHom (C : F →+* F[X])) := fun p q h =>
    Polynomial.map_injective _ C_injective h
  have w763371 : P'.natDegree = P.natDegree := natDegree_map_eq_of_injective w679872 _
  have w163277 : W.natDegree = A.natDegree := by
    rw [hW, ← neg_sub, natDegree_neg, natDegree_sub_C, natDegree_map_eq_of_injective w679872]
  have hPc : ∀ k, w841495 (P'.coeff k) g H := fun k => by
    rw [hP', coeff_map, coe_mapRingHom]
    exact w857715 (hP.2 k) (fun j => (w189626 P k j).2.trans w550723) hH
  have w292249 : ∀ k, w841495 (W.coeff k) g H := fun k => by
    rw [hW, w681963]
    exact w855876 hA w259668 w318764 w081617 hH hg k
  have h0 : w841495 (0 : F[X][X]) g H := ⟨⟨by simp, fun i => by simp⟩, fun i j => by
    simp [w840184, hH]⟩
  refine ⟨P'.resultant W, ?_, ?_, ?_⟩
  · intro hres
    let χ : F[X][X] →+* F[X] := mapRingHom (evalRingHom (0 : F))
    have hcomp : χ.comp (mapRingHom (C : F →+* F[X])) = RingHom.id F[X] := by
      ext <;> simp [χ]
    have w325582 : P'.map χ = P := by
      rw [hP', Polynomial.map_map, hcomp, Polynomial.map_id]
    have w815635 : χ e = 0 := by simp [χ, w681963]
    have w905732 : W.map χ = -A := by
      rw [hW, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hcomp, Polynomial.map_id,
        w815635, map_zero, zero_sub]
    have w428092 := resultant_map_map P' W P'.natDegree W.natDegree χ
    rw [w325582, w905732, w763371, w163277] at w428092
    have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB0, h⟩
    have ha0 : a ≠ 0 := fun h => w592256 (h ▸ isAlgebraic_zero)
    have w671926 : w588340 t y (-A) ≠ 0 := by
      simp only [w588340, eval₂_neg]
      rw [← he]
      exact neg_ne_zero.mpr (mul_ne_zero hBt ha0)
    have w713276 := w707291 hM w671926
    rw [resultant, natDegree_neg] at w713276
    apply w713276
    rw [← resultant, w428092, ← w763371, ← w163277]
    exact (congrArg χ hres).trans (map_zero χ)
  · have w023342 : ∀ i j, w841495 (P'.sylvester W P'.natDegree W.natDegree i j) g H :=
      w077542 (fun s => w841495 s g H) P' W _ _ hPc w292249 h0
    have w557112 := w209112 (P'.sylvester W P'.natDegree W.natDegree) (d := g) (E := H)
      (fun i j => (w023342 i j).1) (fun i j k l => (w023342 i j).2 k l) hH
    have hN : P'.natDegree + W.natDegree ≤ 2 * g := by
      rw [w763371, w163277]; have := hP.1; have := hA.1; omega
    obtain ⟨hb1, hb2⟩ := w810593 hG hg hN
    have hres : P'.resultant W = (P'.sylvester W P'.natDegree W.natDegree).det := rfl
    rw [hres]
    refine ⟨⟨w557112.1.1.trans hb1, fun i => (w557112.1.2 i).trans hb1⟩, fun k l => (w557112.2 k l).trans ?_⟩
    have hb2' : (2 * ((P'.natDegree + W.natDegree).factorial : ℝ) *
        (4 * ((((P'.natDegree + W.natDegree) * g : ℕ) : ℝ) + 1) ^ 2) ^ (P'.natDegree + W.natDegree))
        ≤ (G^[3] g : ℝ) := by exact_mod_cast hb2
    exact mul_le_mul_of_nonneg_right hb2' (by linarith)
  · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P' W le_rfl le_rfl
      (Or.inl (by rw [w763371]; exact hM.natDegree_pos.ne'))
    let φ : F[X][X] →+* K := eval₂RingHom (aeval a : F[X] →ₐ[F] K).toRingHom t
    have w859596 : φ.comp (mapRingHom (C : F →+* F[X])) = (aeval t : F[X] →ₐ[F] K).toRingHom := by
      ext <;> simp [φ]
    have w595624 : (P'.map φ).eval y = 0 := by
      rw [hP', Polynomial.map_map, w859596, eval_map]
      exact hM.root
    have w063781 : φ e = aeval t B * a := by
      simp only [φ, w681963, map_mul, coe_eval₂RingHom, eval₂_C]
      simp only [eval₂_map, aeval_def]
      congr 1
      · congr 1; exact RingHom.ext fun c => by simp
      · simp
    have w395006 : (W.map φ).eval y = 0 := by
      rw [hW, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, w859596, eval_sub, eval_C,
        eval_map, w063781, he]
      simp
    have key := congrArg (fun r => (r.map φ).eval y) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, w595624, w395006, zero_mul, add_zero] at key
    simpa [w588340, φ] using key.symm

end w387988.w897473.w251721
