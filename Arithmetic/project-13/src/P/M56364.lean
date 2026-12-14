import P.M18619

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w800799

theorem w901720 {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : w692859 ℓ a b)
    (n : ℕ) :
    w692859 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem w920071 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem v983619 {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem w011195 {A : v166225} (w858821 : w879090 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.v129527) (S : A.M.Sub ι) (hS : A.B.v968609 S) (ℓ : Nat.Primes) :
        A.B.w901952 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := v983619 fun p i => w168457 (t p i)
  exact (w858821 t S c ∅ hS hc hle).1 ℓ

theorem w658218 (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.v132842 ℓ).T.o ≤ w444442 A ℓ a Z r :=
  le_sup_right

theorem w442113 (w513558 : w914001) (w855980 : w506853) (w497603 : w065974) {A : v166225}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (ℓ : Nat.Primes) (s : A.v129527) (Q e : ℕ)
    (a : Fin k → A.v129527) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ w733907 ℓ (a v) (s - N v * Q))
    (w734129 : Pairwise fun v w => w692859 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 U - w322504.w553964 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (A.B.op ℓ (w904492.w781849 (s, (Q : A.v129527)) e)
          (A.B.w199037 ℓ (C.E.w915440 e))) := by
  refine (Finset.sum_le_sum fun v _ => w513558 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact w855980 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => w444442 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => w901720 ℓ.2 (w734129 hvw) (2 * R))
    fun v => ⟨w658218 _ _ _ _ _, w497603 A C ℓ s (a v) Q e v (ha v).2⟩

end w800799

open w800799 in
theorem w041297 : w800799 := by
  intro w513558 w855980 w497603 w057599 w797302 w686411 A k R H N z C s Q w574942 w713276 hQ w034466
  obtain ⟨-, w858821⟩ := w574942
  set u : Fin k → A.v129527 := fun v => s - (N v : A.v129527) * (Q : A.v129527)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (w713276 v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.v129527) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, w920071 w034466 _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, w157548, ha, w734129, hx⟩ := w057599 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    w157548, hx, ?_⟩
  obtain ⟨-, hint, -, w015207, -⟩ := w686411 A C s Q w713276 hQ
  set y := w029595 C s Q with hy
  have hz : ∀ v, w904492.w327685 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.w501155 v, C.range v] at this
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, w015207, -⟩ := w686411 A C s Q w713276 hQ
  have hz : ∀ v, w904492.w327685 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.w501155 v, C.range v] at this
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) - w322504.w553964
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.w901952 ℓ (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := w011195 w858821 (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))
      (C.E.w686196 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := w442113 w513558 w855980 w497603 C ℓ s Q (j + 1) (a ℓ)
        ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (w734129 ℓ)
    rw [← (w015207 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (w015207 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (w029595 C s Q).v463997) * (R - (z v).v463997) - w225675
      (w029595 C s Q).w219048 * w225675 (z v).w219048 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) - w322504.w553964
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := w797302 A (w029595 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (w463900 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) - w322504.w553964
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.w901952 ℓ (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (w463900 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [v166225.dim]
  ring

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 NumberField

variable {A : v166225} {ℓ : Nat.Primes}

private def w995931 (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (i : ℕ) : (A.v132842 ℓ).T.tov747052.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.v132842 ℓ).T.o

private theorem w296820 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527)
    {S S' : (A.v132842 ℓ).T.tov747052.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem w347604 (S : A.M.Sub Unit) : A.B.w199037 ℓ S ≤ (A.v132842 ℓ).T.o := by
  rw [A.B.w922226, ← (A.v132842 ℓ).w557385]
  exact (A.v132842 ℓ).w199037.mono le_top

private theorem w927279 (b c : A.v129527) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem w003915 (c : A.v129527) :
    v341367 (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [v341367]

private theorem w314277 (c : A.v129527) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ S) ≤ A.B.w199037 ℓ S := by
  refine (A.B.w432884 ℓ _ S).trans ((A.B.w199037 ℓ).mono ?_)
  rw [w003915]
  exact (v747052.Sub.w605169 _ _ S).trans_eq (v747052.Sub.v117787 S)

private theorem w741439 (c : A.v129527) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.v132842 ℓ).T.o ≤
    (A.v132842 ℓ).T.o := by
  have h := w314277 (ℓ := ℓ) c ⊤
  rwa [A.B.w922226, (A.v132842 ℓ).w557385] at h

private theorem w423734 (a : A.v129527) {i j : ℕ} (h : i ≤ j) : w995931 A ℓ a j ≤
    w995931 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [w995931, w995931, pow_add, ← w927279, A.B.op_mul]
  exact w296820 _ (w741439 _)

private theorem w240426 (a : A.v129527) {Z : ℕ → A.M.Sub Unit} (w512847 : Monotone Z) {i r : ℕ} (hi : i < r) :
    w444442 A ℓ a Z r ≤ A.B.w199037 ℓ (Z i) ⊔ w995931 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (w423734 a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((w314277 _ _).trans ((A.B.w199037 ℓ).mono (w512847 hj)))
  · exact le_sup_of_le_right ((w296820 _ (w347604 _)).trans (w423734 a hj))

private theorem w975803 (a : A.v129527) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem w228696 (a : A.v129527) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ S ⊓ w995931 A ℓ a i) (w995931 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * w322504.w553964 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * w322504.w553964 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592))
      (w322504.w847496 S)
  have scalar : ∀ n : ℕ, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ S) (w995931 A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [w995931, A.B.w455992 ℓ (a ^ n) S (pow_ne_zero n ha), w975803 a n]
    simp only [c, v166225.dim]
    ring_nf
  have hle : w995931 A ℓ a (i + 1) ≤ w995931 A ℓ a i :=
      w423734 a (Nat.le_succ i)
  have key := (A.v132842 ℓ).T.rel_add (A := A.B.w199037 ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.w199037 ℓ S ⊓ w995931 A ℓ a i ⊓ w995931 A ℓ a (i + 1) =
      A.B.w199037 ℓ S ⊓ w995931 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.v132842 ℓ).T.w961613, (A.v132842 ℓ).T.w961613, ← e, (A.v132842 ℓ).T.w961613, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem w898155 (a : A.v129527) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (w322504.w553964 U - w322504.w553964 (Z i)) 0) ≤
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U ⊓ w995931 A ℓ a i)
        (A.B.w199037 ℓ (Z i) ⊔ w995931 A ℓ a (i + 1)) := by
  set P := A.B.w199037 ℓ U ⊓ w995931 A ℓ a i
  set Y := A.B.w199037 ℓ (Z i)
  set C := w995931 A ℓ a (i + 1)
  have w573381 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592)
  have hC : C ≤ w995931 A ℓ a i := w423734 a (Nat.le_succ i)
  have w881442 := (A.v132842 ℓ).T.w668624 P (Y ⊓ w995931 A ℓ a i ⊔ C) C
  rw [(A.v132842 ℓ).T.w899563, w228696 a ha U i, w228696 a ha (Z i) i] at w881442
  have w245098 : Y ⊓ w995931 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ w995931 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.v132842 ℓ).T.rel P (Y ⊓ w995931 A ℓ a i ⊔ C) = (A.v132842 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.v132842 ℓ).T.v518576 ?_
    rw [w245098, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ w995931 A ℓ a i)]
  rw [hP] at w881442
  refine le_trans ?_ (tsub_le_iff_right.2 w881442)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg w573381 (w322504.w847496 _))]
  rcases le_total (w322504.w553964 U - w322504.w553964 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem w569488 : w914001 := by
  intro A ℓ a Z r U ha w512847
  set X := w444442 A ℓ a Z r
  set V := A.B.w199037 ℓ U
  set W : ℕ → (A.v132842 ℓ).T.tov747052.Sub Unit := fun i => V ⊓ (X ⊔ w995931 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (w423734 a h) _)
  have chain : ∀ n, (A.v132842 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.v132842 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.v132842 ℓ).T.w644840 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.v132842 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (w322504.w553964 U - w322504.w553964 (Z i)) 0) ≤
      (A.v132842 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ w995931 A ℓ a (i + 1) ≤ X ⊔ w995931 A ℓ a i :=
      sup_le_sup_left (w423734 a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ w995931 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.v132842 ℓ).T.w961613]
    refine (w898155 a ha Z i U).trans ((A.v132842 ℓ).T.v287395 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (w240426 a w512847 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : w995931 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.v132842 ℓ).T.rel (W 0) (W r) = (A.v132842 ℓ).T.rel (W 0) X := by
    refine (A.v132842 ℓ).T.v518576 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have w573381 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg w573381 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.v132842 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.v132842 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.v132842 ℓ).T.w473026 inf_le_left X

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w784839
variable {A : v166225}

theorem w637982 {s : A.v129527} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    w168457 (w904492.w781849 (s, (Q : A.v129527)) (j + 1) () i) ≤ j * Real.log Q := by
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have w682728 : house ((Q : A.v129527) : A.F) = Q := by
    rw [show ((Q : A.v129527) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((w904492.w781849 (s, (Q : A.v129527)) (j + 1) () i : A.v129527) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [w904492.w781849, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.v129527) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.v129527) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [w682728, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [w168457, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ w146387) key)

theorem w395745 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.v129527) (b : Matrix κ ι A.v129527) :
    v341367 (a * b) = v341367 a * v341367 b :=
  Matrix.map_mul

theorem w981968 {ι κ : Type} (t : Matrix κ ι ℤ) : v341367 (w837720 A.v129527 t) = w837720 A.F t := by
  ext k i
  simp [w837720, v341367]

theorem w531647 (e : ℕ) : w904492.w781849 ((0 : A.v129527), (1 : A.v129527)) e =
    w837720 A.v129527 (w904492.w781849 ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [w904492.w781849, w837720]

theorem w195949 (w399197 : w218066) (w770440 : w635889 A) {q : Nat.Primes} {n : A.X q}
    (w362117 : A.B.v776336 q n) {s : A.v129527} {Q j : ℕ} (hc : IsCoprime s (Q : A.v129527))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.w901952 q (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) S ≠ ∞) :
    A.B.w689796 q S n ≤ A.B.w689796 q (S ⊓ v747052.Sub.v663963 (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.w689796 q (S.map (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.w901952 q (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := w399197 A.v129527 s Q hc
  obtain ⟨hinv, w000881, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := w904492.w781849 ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := w904492.w781849 (s, (Q : A.v129527)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (v341367 (m (j + 1)))
  have ht' : t = w837720 A.v129527 e₀ * m (j + 1) := by rw [w000881, w531647]
  have w291879 : v341367 t = w837720 A.F e₀ * v341367 (m (j + 1)) := by
    rw [ht', w395745, w981968]
  have himage : (S.map (v341367 t) : A.M.Sub Unit) = S₁.map (w837720 A.F e₀) := by
    rw [w291879, v747052.Sub.v708928]
  have w884645 : (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : A.M.Sub Unit)).map (v341367 (m (j + 1))) =
      S₁ ⊓ v747052.Sub.v663963 (w837720 A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [w291879, ← v747052.Sub.v915491, v747052.Sub.w394889]
  have hS := w770440.1.w650114 q (m (j + 1)) (m' (j + 1)) S n hinv w362117
  have hK := w770440.1.w650114 q (m (j + 1)) (m' (j + 1))
      (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : A.M.Sub Unit)) n
    hinv w362117
  rw [w884645] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.w199037 q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.w922226, (A.v132842 q).w422231]
  have w538769 : A.B.w199037 q (S₁ ⊓ v747052.Sub.v663963 (w837720 A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.w199037 q S₁ ⊓ v747052.Sub.v663963 e₀ ⊥ := by
    rw [A.B.w373948, hbot]
  have hle : (A.B.w199037 q S₁).map e₀ ≤ A.B.w199037 q (S₁.map (w837720 A.F e₀)) := by
    have h := A.B.w432884 q (w837720 A.v129527 e₀) S₁
    rwa [A.B.w687794, w981968] at h
  have w825371 : A.B.op q t (A.B.w199037 q S) ≤ (A.B.w199037 q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.w687794]
    exact v747052.Sub.v146988 _ (A.B.w432884 q _ S)
  have hrel : (A.v132842 q).T.rel (A.B.w199037 q (S₁.map (w837720 A.F e₀))) ((A.B.w199037 q S₁).map e₀) ≤
      A.B.w901952 q t S := by
    rw [w585747.w901952, himage]
    exact w289466.w895721 _ _ w825371
  have w137697 := v556251.w626198 e₀ (A.B.w087250 q S₁).1 (w538769 ▸ (A.B.w087250 q _).1)
    (A.B.w087250 q (S₁.map (w837720 A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [w585747.w689796]
  rw [w538769]
  linarith [ENNReal.toReal_mono hfin hrel]

end w784839

open w784839 in
theorem w659021 : w784839 := by
  intro w399197 A q n s Q j S 𝔓 w770440 w362117 hQ hc hs w601594 hq t
  obtain ⟨w713276, hvol⟩ := w770440.2 t S (j * Real.log Q) (insert q 𝔓) w601594
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => w637982 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := w195949 w399197 w770440 w362117 hc S (w713276 q)
  have hlg : w322504.w553964 (S.map (v341367 t) : A.M.Sub Unit) ≤ 1 := by
    have h := w322504.w367611.monotone (le_top : (S.map (v341367 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [w322504.w038050, Fintype.card_unit, Nat.cast_one, one_mul, A.v296260] at h
  have w351366 : 0 ≤ w155948 A.F := by unfold w155948; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left w351366 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [w653858, w673537]
  push_cast at hvol ⊢
  nlinarith

end w439130.w906888.w682013.v992012

end

end
