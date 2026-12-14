import P.M53624

set_option autoImplicit false
noncomputable section
namespace w810138.w107632
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure w682678 (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, v644959 e x ∈ H
  id : ∀ x ∈ H, v644959 e x = N • x
  sym : ∀ x y, (v644959 e x * y).trace = (x * v644959 e y).trace

theorem w246497 {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem v601406.proj (I : v601406 st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : w682678 H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (v644959 e x * st (v644959 e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine w246497 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (v644959 e x * st (v644959 e x)).trace = N * (x * st (v644959 e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem v601406.w059037 (I : v601406 st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem v601406.v477196 (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem v601406.w533897 (I : v601406 st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : w682678 M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (v644959 (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, w408068, w408068, w758082, w758082]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.w059037 y (v644959 p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.w059037 _ _).trans ?_
    have h5 : ((y * v644959 p (b q) - v644959 p (b q) * y) * st (y * v644959 p (b q) - v644959 p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem v601406.w943877 (I : v601406 st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : w682678 M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (w751357 : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (w560020 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (v644959 (ad x * ad (st x) * p) y * st y).trace =
      (v644959 (ad (st x) * p) y * st (v644959 (ad (st x) * p) y)).trace := by
    intro y
    rw [w408068, w408068, w408068, w758082, w758082]
    have hz := hp.mem y
    have hw := w751357 x hx _ (w751357 _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (v644959 p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (v644959 p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize v644959 p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.w999366 _ (h q (Finset.mem_univ _))
  refine I.w999366 x ?_
  rw [Matrix.trace_mul_comm]
  refine w560020 _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := w846534 z
    rwa [← h2, w408068, hp.id z hz, one_smul, w758082] at this
  rw [← w906897, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem v601406.v537254 (I : v601406 st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : w682678 H N e) (hp : w682678 M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (w751357 : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (w560020 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (v644959 e (single q.1 q.2 1)) * ad (v644959 e (single r.2 r.1 1)) * p).trace) :
    (∀ x, v644959 T x ∈ M) ∧ (∀ x, v644959 T (x - v644959 p x) = 0) ∧ (∀ x ∈ M, v644959 T x = 0 → x = 0) ∧
      ∀ x, (v644959 T x * st (v644959 T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (v644959 T x * y).trace = (ad (v644959 e x) * ad (v644959 e y) * p).trace :=
    w782734 (LinearMap.mk₂ ℝ (fun x y => (ad (v644959 e x) * ad (v644959 e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, w512220, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, w758509, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, w512220, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, w758509, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, v644959 e (x - v644959 p x) * z - z * v644959 e (x - v644959 p x) = 0 := by
    intro x z hz
    refine I.w999366 _ ?_
    have h1 := w751357 _ (hle hz) _ (hM _ (w751357 _ (he.mem (x - v644959 p x)) z hz))
    rw [w906897, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, v644959 T x ∈ M := by
    intro x
    have h2 : v644959 T x - v644959 p (v644959 T x) = 0 := by
      refine I.w999366 _ ?_
      generalize st (v644959 T x - v644959 p (v644959 T x)) = y
      have h3 : ad (v644959 e (y - v644959 p y)) * p = 0 := w829925 fun Y => by
        rw [w408068, w758082, w846534, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.w999366 _ ?_
    generalize st (v644959 T (x - v644959 p x)) = y
    have h3 : ad (v644959 e (x - v644959 p x)) * ad (v644959 e y) * p = 0 := w829925 fun Y => by
      rw [w408068, w408068, w758082, w758082, w846534, hc _ _ (w751357 _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.w943877 hp hM (fun a ha => w751357 a (hle ha)) w560020 x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), w758509, w758509,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine w246497 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.w533897 hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (v644959 T x))
    rw [I.inv, Matrix.trace_mul_comm (st (v644959 T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem v601406.den (I : v601406 st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : w682678 H N (v.map (Int.castRingHom ℝ)))
    (hp : w682678 M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (w751357 : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (w560020 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (v644959 e (single q.1 q.2 1)) * ad (v644959 e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (v644959 v (single q.1 q.2 1)) * ad (v644959 v (single r.2 r.1 1))).map f =
        ad (v644959 e (single q.1 q.2 1)) * ad (v644959 e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, w600122, w600122, w629108, w629108, hs, hs]
    rw [← hS]
    refine w936535 _ p (((ad (v644959 v (single q.1 q.2 1)) * ad (v644959 v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine w829925 fun Y => ?_
      rw [w408068, hp.id, one_smul]
      rw [w408068, w408068, w758082, w758082]
      exact w751357 _ (he.mem _) _ (w751357 _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, w823203, w748634⟩ := I.v537254 (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle w751357 w560020 hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, w348618, hc, hk⟩ := w242558 (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (w733787 T' (fun x => (v482476 x * st (v482476 x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => v601406.v477196 a c (v482476 x) (v482476 y))
        (fun x => w748634 (v482476 x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.w999366 _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast w348618, fun A => ⟨v644959 (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [w629108, Matrix.map_mul, w408068]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, v644959 (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, w349405] at h
      | succ j ih => intro x hx h; rw [pow_succ, w408068] at h; exact w823203 x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [w629108, Matrix.map_mul]
    generalize A.map f = x
    have h1 : v644959 ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (v644959 p x) = 0 := by
      refine hinj k _ ?_ (by rw [← w408068, hk', w846534])
      rw [w931305, w084188, w349405, w408068]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [w931305, w084188, w349405, sub_eq_zero] at h1
    have h2 : v644959 (T' * U.map f) (x - v644959 p x) = 0 := by rw [hc', w408068, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end w810138.w107632
