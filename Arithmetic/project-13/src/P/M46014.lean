import P.M29951
import P.M13400
import P.M63122
import P.M56708
import P.M80518
import P.M33068
import P.M89775
import P.M39212

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w025542
variable {A : v166225} {k : ℕ}

theorem w008830 (E : A.B.w494126 k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.w546686 ℓ (w645948.ev 0 e) (E.w915440 e) ≠ ⊤ := by
  have sum := A.dg.summable (w645948.ev 0 e) (E.w915440 e) (E.w686196 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem w258514 (w397415 : w237942.w539729) (E : A.B.w494126 k) {s u : A.v129527} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.w932892 (0, 1)) (h1 : E.w932892 ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.w928336 ℓ (u ^ G) ((E.v892529 (0, 1)).step a)
        ((E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      w237942.w574944 A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.w928336 ℓ (u ^ G) ((E.v892529 (0, 1)).step a)
    ((E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : w904492.w327685 (E.v892529 (0, 1)) E.w492462 := E.w775319 h0 ▸ E.w093978 h0.1
  have hI1 : w904492.w327685 (E.v892529 ((s : A.F), 1)) E.w492462 := E.w775319 h1 ▸ E.w093978 h1.1
  have w654377 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.w492462)).image (fun j : ℕ => (E.w492462 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.w492462 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.w492462 : ℝ) := by exact_mod_cast h
      have e0 : (E.v892529 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.v892529 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.v892529 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.w492462 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, w585747.w928336, e0, e1]
      rw [(A.v132842 ℓ).T.w644840 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.w492462 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.w492462 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.w492462 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.v892529 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.v892529 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, w585747.w928336, e0]
      rw [(A.v132842 ℓ).T.w644840 (((A.B.w199037 ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have w660186 : ∀ j ∈ Finset.range (2 * E.w492462),
      f ((E.w492462 : ℤ) - j) ≤ (A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))).toReal := by
    intro j _
    have w424931 := w397415 A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, w585747.w928336]
    push_cast
    exact ENNReal.toReal_mono (w008830 E ℓ (j + 1)) w424931
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.w492462), f ((E.w492462 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.w492462), (A.B.w546686 ℓ (w645948.ev 0 (j + 1))
        (E.w915440 (j + 1))).toReal :=
        Finset.sum_le_sum w660186
    _ = w237942.w574944 A E ℓ := rfl

theorem w716618 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        w993491 2000 k R H := by
  have w463900 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold w993491
  push_cast at w463900 hsq ⊢
  nlinarith [mul_nonneg hsq w463900]

end w025542

open w025542 in
theorem w010937 (w105017 : w237942.w720238) (w397415 : w237942.w539729) : w036099 := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.w932892 (0, 1) := by
    have h := w514021.w098432.v187697 C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.w932892 ((s : A.F), 1) := w514021.w098432.v187697 C hsN
  have w209224 : C.v892529 0 = C.E.v892529 (0, 1) := by simp [v166225.w569116.v892529]
  have w181890 : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  set w052118 : ℝ := ∑ v, A.D (z v) - A.D (C.v892529 0) + w993491 2000 k R H with w738232
  set f : ℤ → ℝ := fun a => A.B.w955899 q (u ^ G) ((C.v892529 0).step a)
      ((C.v892529 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ w052118 := by
    classical
    set S := (w075803.v232698.v928440 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := w105017 A C.E h0 S
    rw [w181890, C.w634693] at hT
    simp only [C.w501155] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.w928336 ℓ (u ^ G) ((C.E.v892529 (0, 1)).step a)
            ((C.E.v892529 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, w585747.w955899, Finset.mul_sum, v166225.w569116.v892529, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * w237942.w574944 A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (w258514 w397415 C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, w237942.w574944 A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ w052118 := by
          rw [w738232, w209224]
          linarith [w716618 k R H]
  have w713276 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le w713276 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => w052118) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end w439130.w906888.v602443

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w310089

theorem w413219 (e : ℕ) (k : Unit) (i : Fin e) : (w645948.ev 0 e k i).natAbs ≤ 1 := by
  rw [w645948.w606511]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end w310089

theorem w984048 : ∀ (_ : w439130.w906888.v602443.w514021.w538283), w296078 := by
  intro w858821 A e S hS
  have h := w858821 A (w645948.ev 0 e) S 1 hS one_ne_zero (w310089.w413219 e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w367032

theorem w346928 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w991282 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem w857663 (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (w781849 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [w781849, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem w785389 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ}
    (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.w915440 (j + 1)).map (w837720 A.F (w781849 p (j + 1))) =
      (E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    show ((E.w492462 : ℤ) - ⌈(E.w492462 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.w492462 : ℝ) - j⌉ = (E.w492462 : ℤ) - j := by
      rw [show (E.w492462 : ℝ) - j = (((E.w492462 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.w542641 hp, hidx]
  exact congrArg (fun t => (E.w915440 (j + 1)).map t) (w805920 (Int.castRingHom A.F) p (j + 1))

end w367032

open w367032 in
theorem w523533 : ∀ (_ : w439130.w906888.v602443.w514021.w538283), w219998 := by
  intro w858821 A k E p j hcop hp hj
  have pos := w991282 hcop
  have K := w858821 A (w781849 p (j + 1)) (E.w915440 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (w346928 A E (j + 1)) (pow_ne_zero j (by omega)) (w857663 p j)
  rw [w785389 A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : w894435 (j + 1 + 1) ≤ w894435 (4 * E.w492462 + 1) := w818903 (by omega)
  have h₀ := w075866 (4 * E.w492462 + 1)
  have hK : v542752 A (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤
      w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j)) * (j * ht p) + 2 * w894435
          (j + 1 + 1) := by
    unfold v542752
    rw [ht, w785389 A E hp j]
    exact K
  linarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w605868
open w439130.w906888.v602443.w514021.v262492

theorem w581320 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem w157777 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (w904492.w369979 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold w904492.w369979
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := w581320 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem w058772 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (w904492.w428476 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold w904492.w428476
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := w581320 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : v166225) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem w073068 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 A.F (s * t) =
    w837720 A.F s * w837720 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem w225191 [DecidableEq ι] (q : ℤ) : w837720 A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w192228 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (w837720 A.F l)).map (w837720 A.F t) = S := by
  rw [v747052.Sub.v708928, ← w073068, h, w225191,
    v747052.Sub.w583701 (Int.cast_ne_zero.2 hq).isUnit, v747052.Sub.v117787]

theorem w587067 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (w837720 A.F l) ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← v747052.Sub.w394889, v747052.Sub.v915491, ← w073068, h, w225191,
    v747052.Sub.w956577 (Int.cast_ne_zero.2 hq).isUnit, v747052.Sub.w814341, inf_bot_eq,
        v747052.Sub.v985778]

theorem w902402 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (w837720 A.F l) ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [v747052.Sub.v750146, v747052.Sub.v915491, ← w627754.w737063, ← w073068,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show w837720 A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    v747052.Sub.v306500]
  exact le_top

theorem w464055 [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.tow058570.v968609 (S.map (w837720 A.F l))) :
    padicValInt ℓ q * w322504.w553964 S ≤ (A.B.w546686 ℓ t (S.map (w837720 A.F l))).toReal := by
  have w713276 : A.B.w546686 ℓ t (S.map (w837720 A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have w721173 : (S.map (w837720 A.F l)).map (w837720 A.F s) = S := by
    simpa using w192228 A one_ne_zero (by rw [hs, one_smul]) S
  have e := w448521 w289298 A ℓ t (q • s) (S.map (w837720 A.F l)) (w902402 A h hs S)
  rw [e, w679781 w289298 A ℓ q s _ hq, w721173] at w713276 ⊢
  rw [ENNReal.toReal_add (fun h' => w713276 (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem w091702 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.tow058570.v968609 (S.map (w837720 A.F l))) :
    w322504.w553964 S * Real.log |(q : ℝ)| ≤ A.B.v918804 t (S.map (w837720 A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.w546686 ℓ t (S.map (w837720 A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((w000981 q).mul_left (w322504.w553964 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (w464055 A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem w381188 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem w404248 (w858821 : w439130.w906888.v602443.w514021.w538283) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.tow058570.v968609 S) :
    A.dg.deg (S.map (w837720 A.F l)) ≤ A.dg.deg S - w322504.w553964 S * Real.log (c.natAbs : ℝ) + 2 * w894435
        (2 * e + 1) := by
  have hX : A.B.tow058570.v968609 (S.map (w837720 A.F l)) := v747052.v968609.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := w858821 A t (S.map (w837720 A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [w587067 A hq h, w192228 A hq h, (w511907 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := w091702 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := w381188 e (L := w322504.w553964 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [v747052.Sub.w791961 S ⊥, w322504.w629957]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end w605868

open w605868 in
theorem w987530 : ∀ (_ : w439130.w906888.v602443.w514021.w538283), w011423 := by
  intro w858821 A p e S hcop hS
  obtain ⟨s, hs⟩ := w904492.w915827 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := w404248 A w858821 hc hs (w904492.w998862 _ _ e)
      (w157777 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := w404248 A w858821 hc hs (w904492.w008266 _ _ e)
      (w058772 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end w439130.w906888.v602443.w237942

end

end
