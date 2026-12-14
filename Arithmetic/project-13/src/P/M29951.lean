import P.M35333
import P.M62650

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w574944 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.w492462), (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w809431 : Prop :=
  ∀ (A : v166225) (y : A.M.F) (R : ℕ), A.w152852 y → w904492.w327685 y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.v957260 (y.step i)

def w897541 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ), e ≤ 2 * E.w492462 + 1 → 1 ≤ E.w492462 →
    ∑ v, -A.D (E.z v) - 300 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ A.dg.deg (E.w915440 e)

def w296078 : Prop :=
  ∀ (A : v166225) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.tow058570.v968609 S →
    A.dg.deg S + A.B.v918804 (w645948.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).v663963 (w837720 A.F (w645948.ev 0 e))) +
        A.dg.deg (S.map (w837720 A.F (w645948.ev 0 e))) + 2 * w894435 (e + 1)

def w436776 : Prop :=
  ∀ (A : v166225) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.tow058570.v968609 S →
    A.dg.deg (S.map (w837720 A.F (w645948.w995356 e))) ≤ A.dg.deg S + 2 * w894435 (2 * e + 1)

def w435915 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k), E.w932892 (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.w915440 e) - A.dg.deg (E.w915440 (e + 1)) + A.v957260 ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
        4 * w894435 (2 * e + 2)

def w720238 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k), E.w932892 (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, w574944 A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.v892529 (0, 1)) + 400 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)

end w439130.w906888.v602443.w237942

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w436776
universe u

def w576240 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem w096361 (F : Type) [Field F] (e : ℕ) :
    w223589 F (w576240 e) * w837720 F (w788089 (Fin 1) (Fin e)) = w837720 F (w645948.w995356 e) := by
  ext k j
  simp [Matrix.mul_apply, w223589, w788089, w904492.w271316, w576240]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem w502635 (F : Type) [Field F] (e : ℕ) :
    (w837720 F (w788089 (Fin 1) (Fin e))).transpose * w837720 F (w788089 (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, w788089, Matrix.one_apply, eq_comm]

theorem w791160 {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).v663963 t = A := by
  rw [v747052.Sub.v466605]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).v663963 t = (((⊥ : M.Sub κ).v663963 t).map t).map s := by
        rw [v747052.Sub.v708928, h, v747052.Sub.v117787]
    _ ≤ (⊥ : M.Sub κ).map s := v747052.Sub.v146988 s ((v747052.Sub.v144200 t).l_u_le ⊥)
    _ = ⊥ := v747052.Sub.v985778 s

theorem w641644 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * w894435 (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, w894435]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end w436776

open w436776 in
theorem w678200 : w436776 := by
  intro A e S hS
  have hY : A.B.tow058570.v968609 (S.map (w837720 A.F (w788089 (Fin 1) (Fin e)))) := v747052.v968609.map _ hS
  have hX : S.map (w837720 A.F (w645948.w995356 e)) =
      (S.map (w837720 A.F (w788089 (Fin 1) (Fin e)))).map (w223589 A.F (w576240 e)) := by
    rw [v747052.Sub.v708928, w096361]
  have cut := A.dg.cut _ hY
  rw [w791160 (w502635 A.F e)] at cut
  have left := A.dg.nonpos _ (v747052.v968609.map (w837720 A.F (w179921 (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.v918804 (w179921 (Fin 1) (Fin e)) (S.map (w837720 A.F (w788089 (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := w641644 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w435915

theorem w346928 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w024237 (F : Type) [Field F] (e : ℕ) : w837720 F (w645948.ev 0 e) =
    w781849 ((0 : F), 1) e := by
  ext k i
  simp [w781849]

theorem w907311 (F : Type) [Field F] (e : ℕ) : w837720 F (w645948.w995356 e) = w271316 (1 : F) 0 e := by
  ext i j
  simp [w271316]

theorem w014545 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (h₀ : E.w932892 (0, 1)) (e : ℕ) :
    E.w915440 (e + 1) ⊓ (⊥ : A.M.Sub Unit).v663963 (w837720 A.F (w645948.ev 0 (e + 1))) =
      (E.w915440 e).map (w837720 A.F (w645948.w995356 e)) := by
  have off : E.w932892 (0, -1) := ⟨by simp, fun v => by simpa [v999155.v957874] using h₀.2 v⟩
  rw [w024237, w907311, w599708 (by simp), neg_zero, ← E.w933833 off e,
      v747052.Sub.v116500,
    inf_comm]

theorem w701257 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (h₀ : E.w932892 (0, 1)) (e : ℕ) :
    (E.w915440 (e + 1)).map (w837720 A.F (w645948.ev 0 (e + 1))) =
        (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - e) = e + 1 := by
    show ((E.w492462 : ℤ) - ⌈(E.w492462 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.w492462 : ℝ) - e⌉ = (E.w492462 : ℤ) - e := by
      rw [show (E.w492462 : ℝ) - e = (((E.w492462 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.w542641 h₀, hidx, w024237]

end w435915

open w435915 in
theorem w989515 : ∀ (_ : w296078) (_ : w436776), w435915 := by
  intro w537813 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ ≤
      A.B.v918804 (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (w645948.ev 0 (e + 1)) _
        (w346928 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := w537813 A _ (w346928 A E (e + 1))
  have h₂ := hMul A _ (w346928 A E e)
  rw [w014545 A E h₀, w701257 A E h₀] at h₁
  have h₄ : w894435 (e + 1 + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  have h₅ : w894435 (2 * e + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  unfold v166225.v957260
  linarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w720238
variable {A : v166225} {k : ℕ} (E : A.B.w494126 k)

theorem w346928 (e : ℕ) : A.B.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w893040 (h₀ : E.w932892 (0, 1)) : A.w152852 (E.v892529 (0, 1)) := by
  rw [← E.w775319 h₀]
  refine ⟨(E.w677824.image (·.v892529 (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [w904492.v999155.w567093, E.w515711 _ h₀.1]
  exact v747052.v968609.map _ (E.w686196 (fun v => (E.fin v).2) _ _).1

theorem w093978 (h₀ : E.w932892 (0, 1)) : w904492.w327685 (E.v892529 (0, 1)) E.w492462 :=
  E.w775319 h₀ ▸ E.w093978 h₀.1

theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.w858857 v = 0 := by
    ext i j
    have : (E.w858857 v i j).natAbs ≤ v232916 (E.w858857 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem w716618 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * w894435 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have w837062 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) w837062
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [w894435]
  push_cast at this ⊢
  linarith

theorem w032453 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.v957260 (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.v957260 (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end w720238

open w720238 in
theorem w369712 (w878374 : w435915) (w123472 : w897541) (w105017 : w809431) :
    w720238 := by
  intro A k E h₀ s
  have hD := w105017 A _ E.w492462 (w893040 E h₀) (w093978 E h₀)
  have lhs : ∑ ℓ ∈ s, w574944 A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.w492462),
      ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ := by
    simp only [w574944, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.w285291 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have w423081 : A.D (E.v892529 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [w423081, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.w492462),
        ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.w915440 e) - A.dg.deg (E.w915440 (e + 1))) + A.v957260
              ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
            4 * w894435 (4 * E.w492462) := fun e he => by
      have step := w878374 A E h₀ s e
      have w194281 : w894435 (2 * e + 2) ≤ w894435 (4 * E.w492462) :=
          w818903 (by have := Finset.mem_range.1 he; omega)
      linarith
    have w033192 : ∑ e ∈ Finset.range (2 * E.w492462), (A.dg.deg (E.w915440 e) - A.dg.deg (E.w915440 (e + 1))) =
        A.dg.deg (E.w915440 0) - A.dg.deg (E.w915440 (2 * E.w492462)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.w492462), A.v957260 ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) =
        -A.D (E.v892529 (0, 1)) := by
      rw [w032453, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, w033192, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have w868153 := w123472 A E (2 * E.w492462) (by omega) hR
    rw [Finset.sum_neg_distrib] at w868153
    have top := A.dg.nonpos _ (w346928 E 0)
    have hH := w587268 E hR
    have w194281 := w716618 hR hH
    have w463900 : 0 ≤ Real.log (2 * E.H * E.w492462) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.w492462 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) := mul_nonneg (by positivity) w463900
    nlinarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w860690 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.w932892 (0, 1) → u ≠ 0 →
    E.w932892 ((u : A.F), 1) → A.w152852 z → w904492.w327685 z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.w629235 e).w625229 1 z R - z.v463997 * E.w687699 e) -
        2 * R * (A.B.w546686 ℓ (w645948.ev 0 e) (E.w915440 e)).toReal ≤
      A.B.w689796 ℓ ((E.w915440 e).map (w837720 A.F (w645948.ev u e)))
          ((A.v132842 ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))

def w733280 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.w932892 (0, 1) → u ≠ 0 →
    E.w932892 ((u : A.F), 1) → A.w152852 z → w904492.w327685 z R →
    padicValInt ℓ u * ((E.h A.v296260).w625229 1 z R - z.v463997 * ∑ v, (E.z v).v463997) - 2 * R *
        w574944 A E ℓ ≤
      (A.v132842 ℓ).b (E.v892529 ((u : A.F), 1)) ((A.v132842 ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w250124 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (s : A.F) (j : ℕ), 2 ≤ k → E.w932892 (s, 1) →
    E.w915440 (j + 1) ≤ (w904492.w264436 fun i : Fin (j + 1) =>
      (E.v892529 (s, 1)).step ((E.w492462 : ℝ) - j - (i : ℕ) * k)).map (w904492.w741098 !![1, -s; 0, 1] (j + 1))

def w539729 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) (s u : A.v129527) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.w932892 (0, 1) → E.w932892 ((s : A.F), 1) →
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j)))
      (A.B.w199037 ℓ ((E.v892529 ((s : A.F), 1)).step ((E.w492462 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.v132842 ℓ).T.o) ≤
      A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))

end w439130.w906888.v602443.w237942

end

end
