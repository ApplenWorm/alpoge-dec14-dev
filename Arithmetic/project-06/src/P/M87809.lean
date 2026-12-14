import P.M43834
import P.M66270

noncomputable section
namespace w439130.w906888
open NumberField Polynomial w439130.D w439130.D.v697191 w439130.D.w991617

variable {F : Type} [Field F] [NumberField F]

theorem w706114 {a N : ℕ} {G : (w387038 F)[X]} {α β : F} {lam : w387038 F} (hD : v999155 a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (w172686 : w439130.v896959.w168457 m ≤ B)
    (w312585 : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ w439130.v896959.w168457 y ≤ B)
    (w668885 : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ w439130.v896959.w168457 y ≤ B)
    (w225169 : ∃ y : 𝓞 F, (y : F) = m * α ∧ w439130.v896959.w168457 y ≤ B)
    (w185832 : ∃ y : 𝓞 F, (y : F) = m * β ∧ w439130.v896959.w168457 y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)),
      w569867 w452882 = G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F) ∧
      w977590 a N w452882 ∧ v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, w439130.v896959.w168457 ((w452882.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, w439130.v896959.w168457 (((derivative w452882).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      w439130.v896959.w168457 α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ w439130.v896959.w168457 β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, w439130.v896959.w168457 (w359168.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with w726349
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with w357003
  have ha := hD.a1
  have hN := hD.N2
  have w118301 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have w933290 : Real.log (max 1 (house (m : F))) ≤ B := w172686
  have w816495 : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := w312585 i e
    rw [← hy]
    exact hl
  have w788004 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := w668885 e
    rw [← hy]
    exact hl
  have w330732 : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := w312585 i e
    exact ⟨y, hy⟩
  have w133507 : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := w668885 e
    exact ⟨y, hy⟩
  obtain ⟨w686618, w877391, w297246⟩ := w225169
  obtain ⟨w773347, w928946, w245584⟩ := w185832
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have w332441 : 1 + B + ℓ ≤ M := by rw [w357003]; nlinarith
  have w646646 : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : w387038 F).coeff e = 0 := fun e => by simp
  have w486323 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have w495959 : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have w707638 : ∀ i, (G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := w317319 (G.coeff i) m j 0 (fun e _ => w330732 i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [w754740] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, w495959, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨w452882, w498175⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (w707638 i))
  have w387192 : w569867 w452882 = G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F) := w498175
  obtain ⟨w359168, w069379⟩ := RingHom.mem_range.1
    (w317319 lam m j 2 (fun e _ => w133507 e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨w686618, w877391⟩ (R.mul_mem (natCast_mem R j) ⟨w773347, w928946⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have w196031 : v999155 a N (w569867 w452882) (α₁ : F) (w773347 : F) (w359168.map (algebraMap (𝓞 F) F)) := by
    rw [w387192, w069379, hα₁', w928946]
    exact w761238 hD w118301 (j : F)
  have w736285 : w977590 a N w452882 := w032341 RingOfIntegers.coe_injective (w042895.w794376 w196031.form)
  have w371489 : ∀ i e, (((w452882.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (w702063 (m : F) (j : F) : w387038 F →+* w387038 F)).coeff i).coeff e := by
    intro i e
    rw [← w387192, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have w075897 : ∀ i e, w439130.v896959.w168457 ((w452882.coeff i).coeff e) ≤ M := by
    intro i e
    unfold w439130.v896959.w168457
    rw [w371489, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := w188648 (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ w933290
        (w816495 i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have w143865 : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn w143865 ⊢
      rw [w357003]
      nlinarith
    · have hle : house (((w702063 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            w016771]
          exact zero_le_one
        · rw [← hi, w495959, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [w171628]
          · rw [w016771]
            exact zero_le_one
      rw [w140253 hle]
      exact w646646
  have w514489 : ∀ e, w439130.v896959.w168457 (w359168.coeff e) ≤ M := by
    intro e
    unfold w439130.v896959.w168457
    have hce : ((w359168.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * w702063 (m : F) (j : F) lam).coeff e := by
      rw [← w069379, MvPolynomial.coeff_map]
    rw [hce]
    have h := w188648 hD.w605702 (m : F) j 2 (by omega) hB hℓ w933290 w788004 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [w357003]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have w225469 : w439130.v896959.w168457 α₁ ≤ M := by
    unfold w439130.v896959.w168457
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← w877391, ← w928946]
      calc house ((w686618 : F) + (j : F) * (w773347 : F)) ≤ house (w686618 : F) + house (j : F) * house (w773347 : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [w773364]
            exact add_le_add (w803720 w297246) (mul_le_mul_of_nonneg_left (w803720 w245584)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (w970215 (by positivity) h).trans ?_
    linarith
  have w480332 : w439130.v896959.w168457 w773347 ≤ M := by linarith
  have w826361 : ∀ i e, w439130.v896959.w168457 (((derivative w452882).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold w439130.v896959.w168457
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [w970786, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (w452882.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((w452882.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [w773364, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (w803720 (w075897 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact w970215 (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [w736285.deg]; omega), w486323, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, w016771]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨w452882, α₁, w773347, w359168, w387192, w736285, w196031, w075897, w826361, w225469, w480332, w514489⟩

end w439130.w906888
