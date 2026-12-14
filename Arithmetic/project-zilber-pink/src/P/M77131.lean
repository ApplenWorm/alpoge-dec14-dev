import P.M84741

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up)
open W (w467740)
open w581521.w926680.T (v185148 clear)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {T : ℝ}
  {m : ℕ} {V : w427199 D.n ℤ} {R : Fin D.n → v460876 g ℤ}

theorem w776408 {κ : Type} {A A' : Matrix κ κ ℤ} (h : w163463 A = w163463 A') : A = A' :=
  Matrix.ext fun i j => Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
theorem w996073 {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → w295602 a ℤ) : w283547 (∑ i, c i • b i) = ∑ i, (c i : ℝ) • w283547 (b i) :=
  funext fun j => by simp [w283547, w729349, w684624]
theorem w992991 {U : w508236 D.n} (a : D.w668408 U y) (b : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.v804134 y) (s : D.sd y = 0) :
    ∀ u ∈ w398963 U, ∀ u' ∈ w398963 U, ad D.L ℝ u *ᵥ u' = 0 := by
  have c := w359305 (L := D.L) fun x m x' m' => w663332 (b x m x' m')
  have z : w398963 (D.v804134 y) ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 ((w396689 (w115923 (w958473 a.1))).trans (congrArg (2 * ·) s))
  have k : ∀ u ∈ w398963 U, ad D.L ℝ y *ᵥ u = 0 := fun u m => z.le ⟨c y a.2.2 u m, u, rfl⟩
  have e : D.v804134 y ≤ D.w481399 U := sInf_le ⟨fun x m x' m' => w860166.2 fun w n => by
    rw [v511422, w860166.1 m w n, w860166.1 m' w n, w611040, zero_mulVec, mulVec_zero, add_zero],
    w796401.2 fun u m => by rw [w605519, k u m, neg_zero]⟩
  refine fun u m u' m' => w816698 a.1 ?_
  rw [w568010 (k (ad D.L ℝ u *ᵥ u') (w383338 a.2.1 u m u' m')), w519622, w796401.1 (w156905.2 e (c u m u' m')) u m, mulVec_zero, dotProduct_zero,
    neg_neg]
variable (D l) in
def v261831 (y : w295602 D.n ℝ) (T : ℝ) (U : Set (w295602 D.n ℤ)) : Prop := y ∈ Submodule.span ℝ (w283547 '' U) ∧ ∀ u ∈ U, w093127 l *ᵥ w283547 u = w283547 u ∧
  ad D.L ℝ y *ᵥ w283547 u = 0 ∧ w770535 D y (w283547 u) ≤ T ∧ ∀ u' ∈ U, ad D.L ℝ (w283547 u) *ᵥ w283547 u' = 0
theorem tor (nu : w181703) (w652651 : w047011) (n : ℕ) : ∃ c : ℕ, ∀ (D : w063846) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : w473129 D.n), D.n ≤ n →
    w775528 (g := g) D l r τ B q → w873665 l r m V R → y ∈ w409063 D (w093127 l) → w467740 D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, w770535 D y (w283547 (P.1ᵀ i)) ≤ T) → ∃ U, v261831 D l y (T ^ c) U := by
  obtain ⟨c₀, w652651⟩ := w405995 w652651 n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, w966260, U, u1, w780697, w314287, w991243⟩ t t1 t2 w823203 hP => ?_⟩
  obtain ⟨c, c1, w652651⟩ := w652651 D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have w085426 := w992991 u1 w780697 s
  choose b w747348 w583709 using fun i => w991243 (P.1ᵀ i)
  replace w747348 : ∀ i, w283547 (b i) ∈ w398963 U := fun i => w663332 (w747348 i)
  have w462446 : ∀ i, ∀ x ∈ w398963 U, ((N : ℝ) • w283547 (P.1ᵀ i) - w283547 (b i)) ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • w283547 (P.1ᵀ i) - w283547 (b i)) ∘ₗ (w825663 D.L ℝ).mulVecLin).1 (w934931.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (w583709 i x m)
      change ((N : ℝ) • w283547 (P.1ᵀ i) - w283547 (b i)) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 x = 0
      simpa [w283547, w729349, w684624, dotProduct, mulVec, w825663] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 w966260).trans w823203
  have w810668 : ∀ i, w770535 D y (w283547 (b i)) ≤ T ^ 3 := fun i => by
    have e := w462446 i _ (w747348 i)
    have := cs (w283547 (P.1ᵀ i)) (w283547 (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (w568010 (w085426 y u1.2.2 _ (w747348 i))), smul_eq_mul] at e
    refine (w477217 hy.1 (w283547 (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (w283547 (P.1ᵀ i) ⬝ᵥ w825663 D.L ℝ *ᵥ w283547 (b i)) ^ 2 := by
          linear_combination (w770535 D y (w283547 (b i)) - N * (w283547 (P.1ᵀ i) ⬝ᵥ w825663 D.L ℝ *ᵥ w283547 (b i))) * e
      _ ≤ T ^ 2 * (T * w770535 D y (w283547 (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → w295602 D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * w283547 (P.1ᵀ j) ⬝ᵥ w825663 D.L ℝ *ᵥ (w093127 l *ᵥ w283547 (b i) - w283547 (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ w825663 D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ w825663 D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← w668994, ← w668994, w454314, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : w295602 D.n ℝ, (∀ s ∈ Set.range ρ, w283547 s ⬝ᵥ x = 0) ↔ w093127 l *ᵥ ∑ i, x i • w283547 (b i) = ∑ i, x i • w283547 (b i) := fun x => by
    have : ∀ j, w283547 (ρ j) ⬝ᵥ x = m * w283547 (P.1ᵀ j) ⬝ᵥ w825663 D.L ℝ *ᵥ (w093127 l *ᵥ ∑ i, x i • w283547 (b i) - ∑ i, x i • w283547 (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, w283547, w729349, w684624, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := w535793 P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := w652651 ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, w770535 D y u ≤ T ^ 3 → |w283547 (P.1ᵀ j) ⬝ᵥ w825663 D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      w697016 t ((cs _ _).trans (w023054 (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (w477217 hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact w023054 t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((w059277 h hy _).trans_le (w810668 i))) (k _ (w810668 i))).trans
      (v638756 t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (w487574 t (by omega)))
  have w490815 : ∀ j, w283547 (∑ i, v j i • b i) ∈ w398963 U := fun j => Set.mem_of_eq_of_mem (w996073 (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (w747348 i))
  have w269817 : ∀ j, w283547 (∑ i, v j i • b i) = ∑ i, w283547 (v j) i • w283547 (b i) := fun j => (w996073 _ _).trans (by simp only [w283547, w729349, w684624, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := w535793 P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (w747348 i))
    have e : (N : ℝ) • y = ∑ i, c i • w283547 (b i) := sub_eq_zero.1 (w816698 hy.1 (by
      rw [w568010 (w085426 y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, w462446 i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 w314287.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => w283547 (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, w269817 j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(w269817 j).symm ▸ (w _).1 fun s hs => ?_, w085426 y u1.2.2 _ (w490815 j), ?_, Set.forall_mem_range.2 fun i => w085426 _ (w490815 j) _ (w490815 i)⟩
  · simpa [w283547, w729349, w684624, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have w582664 : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (w023054 t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact w023054 t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [w568010 (w085426 y u1.2.2 _ (w490815 j)), w996073]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (w582664 _ _ fun i => w582664 _ _ fun i' => w697016 t ((cs _ _).trans (w023054 t (w810668 i) (w810668 i') (w477217 hy.1 _))))
theorem w252059 (h : w775528 D l r τ B q) (z : w873665 l r m V R) (hy : y ∈ w409063 D (w093127 l)) {U : Set (w295602 D.n ℤ)} {k : ℕ} (u : v261831 D l y (T ^ k) U)
    (t : 2 ≤ T) (t1 : m ≤ T) (t2 : B + q ≤ T) : ∃ U' : Set (v460876 g ℤ), w040329 (τ y) ∈ Submodule.span ℝ (w163463 '' U') ∧ ∀ A ∈ U',
      w238469 (w163463 A) ∧ w040329 (τ y) * w163463 A = w163463 A * w040329 (τ y) ∧ ((w576462 A : ℤ) : ℝ) ≤ T ^ (1 + (2 + k)) ∧ ∀ A' ∈ U', A * A' = A' * A := by
  obtain ⟨Z, w617143, w020316⟩ := w481399 h
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  have w456038 : ∀ a ∈ U, ∀ A ∈ Z, A * w744206 R a = w744206 R a * A := fun a m A m' => w776408 (by
    rw [w798397, w798397, z.hR, mul_smul_comm, smul_mul_assoc, (w617143 A m').2.2.2 _ (u.2 a m).1])
  refine ⟨_, (w020316 y hy).2 m V R z U u.1, ?_⟩
  rintro A (⟨a, m, rfl⟩ | m)
  · obtain ⟨a1, a2, a3, w560602⟩ := u.2 a m
    obtain ⟨w747348, w583709⟩ := z.v558972 h hy a1
    have c : w040329 (τ y) * w163463 (w744206 R a) = w163463 (w744206 R a) * w040329 (τ y) := by rw [z.hR, mul_smul_comm, smul_mul_assoc, w924562 h hy a1 a2]
    refine ⟨w747348, c, (w415748 (v458770 h hy) w747348 c).ge.trans (w583709.trans (w023054 t (t2.trans_eq (pow_one T).symm) (w023054 t (pow_le_pow_left₀
      (Nat.cast_nonneg _) t1 2) a3 (w477217 hy.1 _)) (mul_nonneg (sq_nonneg _) (w477217 hy.1 _)))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    · have := (h.lie _ _ a1 (u.2 a' m').1).2
      rw [w560602 a' m', w698773, w698773, w698773, map_zero, sub_eq_zero] at this
      exact w776408 (by rw [w798397, w798397, z.hR, z.hR, smul_mul_smul_comm, smul_mul_smul_comm, this])
    · exact (w456038 a m A' m').symm
  · refine ⟨(w617143 A m).2.1, (w020316 y hy).1 A m, le_trans (by exact_mod_cast (w617143 A m).2.2.1) (le_trans (a := (B : ℝ)) (by linarith)
      (le_self_pow₀ (one_le_two.trans t) (by omega))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    exacts [w456038 a' m' A m, (w617143 A m).1 A' m']
theorem inj (h : w775528 D l r τ B q) : Set.InjOn τ (w409063 D (w093127 l)) := fun x hx y hy e => by
  have d := w301269 h hx hy
  rw [e, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at d
  have f : w093127 l *ᵥ (x - y) = x - y := by rw [mulVec_sub, hx.2, hy.2]
  have b := w198630 h hx f
  rw [d, mul_zero, zero_mul, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at b
  have t := (h.w033404 x hx _ (w842271 h hx.2 f)).1 ⟨_, rfl⟩
  rw [w698773, b, zero_pow two_ne_zero, trace_zero, eq_comm, mul_eq_zero_iff_left (by exact_mod_cast h.inv.2.2.2.2.ne')] at t
  replace t := w816698 hx.1 t
  rw [mulVec_sub, w567354, zero_sub, neg_eq_zero] at t
  exact w890760 hy.1 hx.1 hy.1 ((w598952 t).trans (w598952 (w567354 y)).symm)

theorem w369346 (k : w738794) : w973420 := fun w293067 nu w398810 w652651 n g q => by
  obtain ⟨c, w420966⟩ := w420966 w293067 w398810 n g q
  obtain ⟨c', tr⟩ := tor nu w652651 n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 w456038 h => ⟨w499379 h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z w512847 => ?_⟩⟩⟩
  · have e := w331445 ((Matrix.mul_assoc _ _ _).trans (w018259 h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (w805591 (τ y) * ((1 - w830936 r (D.co y x)) * fromRows (1 : w300491 g) (0 : w300491 g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (v111333 h hx hy).1 (v111333 h hx hy).2).2, Matrix.one_mul, w805591, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, w420966⟩ := w420966 D l r τ B n1 s1 w456038 h
  obtain ⟨⟨t, t1, t2, w823203, w748634⟩, w420966⟩ := w420966 Z
  obtain ⟨P, δ, w420966⟩ := w420966 y hy w512847
  refine ⟨⟨δ, fun i j => (w420966.w513829 i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 w823203 w420966.hP
  obtain ⟨U', u1, w780697⟩ := w252059 h z hy u t t2 w748634
  exact ⟨U', u1, fun A a => ⟨w917554.1 (w780697 A a).1, by exact_mod_cast (w780697 A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (w780697 A a).2.2.2⟩⟩

end w581521.w926680.R
