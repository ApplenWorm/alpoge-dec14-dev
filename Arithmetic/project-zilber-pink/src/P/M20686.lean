import P.M33608
set_option autoImplicit false
noncomputable section
namespace w228282.v527414
open Matrix w228282 w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w764634 {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem w711798 [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w848856 (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem w227485 (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem w494346 (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem w507268 (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem w439748 {K K' : ℤ} {M : Matrix m n ℤ} (h : w764634 K M) (hK : K ≤ K') : w764634 K' M := fun i j => (h i j).trans hK
theorem w216306 {K : ℤ} {M : Matrix m n ℤ} (h : w764634 K M) : w764634 K (-M) := fun i j => by simpa using h i j
theorem w491728 {K : ℤ} {M : Matrix m n ℤ} (h : w764634 K M) : w764634 K Mᵀ := fun i j => h j i
theorem w010664 {K K' : ℤ} {M M' : Matrix m n ℤ} (h : w764634 K M) (h' : w764634 K' M') : w764634 (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem w899277 {K K' : ℤ} {M M' : Matrix m n ℤ} (h : w764634 K M) (h' : w764634 K' M') : w764634 (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem w931375 {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : w764634 K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : w764634 (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem w394273 [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : w764634 K M) (h' : w764634 K' M') : w764634 (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem w863284 [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : w764634 (Y ^ a) M) (h' : w764634 (Y ^ b) M') : w764634 (Y ^ (a + b + 1)) (M * M') :=
  w439748 (w394273 h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem w063709 {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : w764634 (Y ^ a) M) (hab : a ≤ b) : w764634 (Y ^ b) M :=
  w439748 h (pow_le_pow_right₀ hY hab)
theorem w252072 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : w764634 (Y ^ a) M) (h' : w764634 (Y ^ a) M') :
    w764634 (Y ^ (a + 1)) (M + M') :=
  w439748 (w010664 h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem w281003 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : w764634 (Y ^ a) M) (h' : w764634 (Y ^ a) M') :
    w764634 (Y ^ (a + 1)) (M - M') :=
  w439748 (w899277 h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem w532476 {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : w764634 (Y ^ a) M) :
    w764634 (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact w931375 t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def w688145 (c : ℤ) (a : v460876 g ℤ) (v : w772616 g r ℤ) (S : w599178 r ℤ) : v460876 (g + r) ℤ :=
  reindex (w694113 g r) (w694113 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def w458899 (p q : w772616 g r ℤ) : w599178 r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem w551462 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem w997548 : w764634 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem w380844 (c : ℤ) (a : v460876 g ℤ) (v : w772616 g r ℤ) (S : w599178 r ℤ) :
    (w688145 c a v S).map (Int.cast : ℤ → ℚ) = v602622 (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective j
  simp only [w688145, v602622, w683382, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← w551462, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem w241636 (p q : w772616 g r ℤ) : (w458899 p q).map (Int.cast : ℤ → ℚ) = w601501 (p.map Int.cast) (q.map Int.cast) := by
  simp only [w458899, w601501, w494346, w711798, w507268, w551462]
  rfl

section
variable {a b c d : Type}
theorem w822728 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : w764634 K A) (hB : w764634 K B) (hC : w764634 K C) (hD : w764634 K D) : w764634 K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem w271146 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : w764634 K A) (hB : w764634 K B) : w764634 K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem w363200 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : w764634 K A) (hB : w764634 K B) : w764634 K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem w243332 {K : ℤ} (hK : 0 ≤ K) : w764634 K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem w174182 [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : w764634 K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem w486805 {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : w764634 K M) :
    w764634 K (reindex e f M) := fun i j => h _ _
end

theorem w118407 {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : v460876 g ℤ} {v : w772616 g r ℤ} {S : w599178 r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : w764634 (Y ^ k) a) (w573381 : w764634 (Y ^ k) v) (hS : w764634 (Y ^ k) S) : w764634 (Y ^ (k + 1)) (w688145 c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have w087302 := w394273 (w491728 w573381) (w997548 (g := g))
  have w182131 : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have w815212 : (Fintype.card (w613553 g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [w613553, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans w182131
  exact w486805 _ _ (w822728 (w439748 ha w182131) (w271146 (w243332 h0) (w439748 w573381 w182131))
    (w363200 (w216306 (w439748 w087302 w815212)) (w243332 h0))
    (w822728 (w174182 h0 hc') (w439748 hS w182131) (w243332 h0) (w174182 h0 (hc.trans w182131))))
end

theorem w074627 {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (w081924 : ∀ x y, f (x + y) = f x + f y)
    (w239453 : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [w081924]; exact T.add_mem hx hy
  | smul t x _ hx => rw [w239453]; exact T.smul_mem t hx

theorem w100812 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (w512847 : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (w182151 : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t w512847, B, hB, w182151⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem w272130 {g r : ℕ} (s s' : ℚ) (p p' : w772616 g r ℚ) : w601501 (s • p) (s' • p') = (s * s') • w601501 p p' := by
  simp only [w601501, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem w580215 {g r : ℕ} (p : w772616 g r ℚ) : w601501 p 0 = 0 := by simp [w601501]

theorem w672092 {g : ℕ} : w238469 (0 : v460876 g ℚ) := by simp [w238469]

theorem w421643 (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.w986511 C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have w722820 : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ w722820 hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem w046894 (h1 : w228282.w819929) (h2 : w228282.w867821) : w228282.w642562.w641763.w568173 := by
  intro g r
  have w527559 := (h1 g r).1 ℚ
  have w062960 := (h1 g r).2.2.2
  obtain ⟨-, w490391, w025558⟩ := (h2 g r).1 ℚ
  have w951127 : v602622 (0 : ℚ) (0 : v460876 g ℚ) (0 : w772616 g r ℚ) 0 = 0 := by
    have := (w527559 0 0 1 0 0 0 0 0 0).1; simpa using this
  have w651891 : ∀ (t c : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ), t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (w527559 0 c t 0 a 0 v 0 S).1; rw [w951127, zero_add] at this; simpa using this
  have w659188 : ∀ (c c' : ℚ) (a a' : v460876 g ℚ) (v v' : w772616 g r ℚ) (S S' : w599178 r ℚ), v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (w527559 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 w139207 L 𝔮 hG
    obtain ⟨w190203, w419551, -, w846249, w209012, w075152, w303194, w707706, w536209, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have w595136 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have w221389 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have w597482 : 0 ≤ Y := by positivity
    have w722820 : 1 ≤ Y := by nlinarith
    have w594193 : 2 ≤ Y := by nlinarith
    have w381300 : (N : ℤ) ≤ Y := by nlinarith
    have w715305 : (q : ℤ) ≤ N := by exact_mod_cast w419551
    have w363424 : (0 : ℤ) < q := by exact_mod_cast w190203
    have w287166 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have w101366 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (w613553 g) : ℤ) ≤ Y := by
      simp only [w613553, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have w513829 : w764634 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact w997548
    have w527437 : w764634 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (w846249 i j).trans w381300
    have w459579 : w764634 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (w209012 i j).trans w381300
    have w071167 : (q : ℚ) ≠ 0 := by exact_mod_cast w190203.ne'
    set b : w772616 g r ℚ := w228282.w642562.w641763.w733864 q V₀ with hb
    set c : w599178 r ℚ := w228282.w642562.w641763.w733864 q S₀ with hc
    have w245832 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, w228282.w642562.w641763.w733864, smul_smul, mul_inv_cancel₀ w071167, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, w228282.w642562.w641763.w733864, smul_smul, mul_inv_cancel₀ w071167, one_smul]
    obtain ⟨-, w728137, hconj⟩ := w025558 1 (one_mem _) b c
    have w229893 : v453658 1 b c * v453658 1 (-b) (-c) = 1 := by
      rw [w728137]; simp [w601501, w490391]
    have w826528 : v453658 1 (-b) (-c) * v453658 1 b c = 1 := by
      obtain ⟨-, w689457, -⟩ := w025558 1 (one_mem _) (-b) (-c)
      rw [w689457]; simp [w601501, w490391]
    have hinv : (v453658 1 b c)⁻¹ = v453658 1 (-b) (-c) := Matrix.inv_eq_right_inv w229893
    have hφ : ∀ (t : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ), w238469 a → v453658 1 b c * v602622 t a v S * (v453658 1 b c)⁻¹ =
        v602622 t a (v - a * b + t • b) (S + w601501 b v - (2 : ℚ)⁻¹ • w601501 b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, w229893, Matrix.mul_one]
      simp
    have w883271 := (w062960 true 𝔥 w139207 L w075152).1
    have w775482 : ∀ (t : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ), a ∈ 𝔥 → v ∈ w139207 → S ∈ L →
        v453658 1 b c * v602622 t a v S * (v453658 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha w573381 hS
      exact (w303194 _).1 ((w883271 _).2 ⟨t, by simp, a, ha, v, w573381, S, hS, rfl⟩)
    have w700477 : ∀ {k : ℕ} (M : v460876 (g + r) ℤ), k ≤ 8 → w764634 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (w421643 g r N hk)
    have w007364 : ∀ P Q : v460876 (g + r) ℚ, v453658 1 b c * (P + Q) * (v453658 1 b c)⁻¹ =
        v453658 1 b c * P * (v453658 1 b c)⁻¹ + v453658 1 b c * Q * (v453658 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : v460876 (g + r) ℚ), v453658 1 b c * (t • P) * (v453658 1 b c)⁻¹ =
        t • (v453658 1 b c * P * (v453658 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have w374110 : v453658 1 b c * (0 : v460876 (g + r) ℚ) * (v453658 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have w493827 : v453658 1 b c * (v453658 1 (-b) (-c) * A * v453658 1 b c) * (v453658 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [w229893, Matrix.one_mul, Matrix.mul_assoc, w229893, Matrix.mul_one]
    have w982313 : v453658 1 (-b) (-c) * A * v453658 1 b c ∈ mk true 𝔥 w139207 L := (w303194 _).2 (by rw [w493827]; exact hA)
    obtain ⟨t, -, a, ha, v, w573381, S, hS, hXe⟩ := (w883271 _).1 w982313
    have w554030 : v602622 t a v S = t • v602622 1 0 0 0 + v602622 0 a 0 0 + v602622 0 0 v 0 + v602622 0 0 0 S := by
      rw [w651891, w659188, w659188, w659188]; simp
    rw [← w493827, hXe, w554030, w007364, w007364, w007364, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine w100812 (q : ℚ) w071167 (w775482 1 0 0 0 𝔥.zero_mem w139207.zero_mem L.zero_mem) (w688145 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have w109726 : w764634 (Y ^ 2) ((2 : ℤ) • S₀) := w532476 w597482 2 (by rw [pow_one]; norm_num; linarith) w459579
        refine w700477 _ (show 3 ≤ 8 by norm_num) (w118407 w597482 w101366 ?_ (w243332 (pow_nonneg w597482 2)) (w063709 w722820 w527437 (by norm_num)) w109726)
        rw [abs_of_pos w363424]; nlinarith
      · rw [w380844, hφ 1 0 0 0 w672092, w651891, w245832, w848856, hSc]
        congr 1 <;> simp [w601501] <;> module
    ·
      refine w074627 _ (fun a => v453658 1 b c * v602622 0 a 0 0 * (v453658 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (w707706 ha)
      · beta_reduce; rw [w951127]; exact w374110
      · intro x y; beta_reduce; rw [← w007364, w659188]; simp
      · intro s x; beta_reduce; rw [← conj_smul, w651891]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have w852559 : w764634 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans w381300
      refine w100812 (2 * (q : ℚ) ^ 2) (by positivity) (w775482 0 _ 0 0 ha₀ w139207.zero_mem L.zero_mem)
        (w688145 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-w458899 V₀ (A₀ * V₀))) ?_ ?_
      · have w030833 : w764634 (Y ^ 3) (A₀ * V₀) := w863284 w597482 hcard w852559 w527437
        have w860464 : w764634 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := w063709 w722820 (w532476 w597482 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) w852559 : w764634 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : w764634 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := w216306 (w063709 w722820 (w532476 w597482 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) w030833 : w764634 (Y ^ (1 + 3)) _) (by norm_num))
        have w989030 : w764634 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          w863284 w597482 hcard (w863284 w597482 hcard (w491728 w030833) w513829) w527437
        have w151782 : w764634 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          w863284 w597482 hcard (w863284 w597482 hcard (w491728 w527437) w513829) w030833
        have w977972 : w764634 (Y ^ 7) (-w458899 V₀ (A₀ * V₀)) := w216306 (w281003 w594193 w989030 w151782)
        exact w700477 _ (show 8 ≤ 8 by norm_num) (w118407 w597482 w101366 (by simp; positivity) w860464 h2' w977972)
      · rw [w380844, hφ 0 _ 0 0 (w075152.1 _ ha₀), w651891, w848856, w227485, w848856, w711798, w227485,
          w241636, w711798, w245832]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [w272130, w580215]; push_cast; module
    ·
      refine w074627 _ (fun v => v453658 1 b c * v602622 0 0 v 0 * (v453658 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (w536209 w573381)
      · beta_reduce; rw [w951127]; exact w374110
      · intro x y; beta_reduce; rw [← w007364, w659188]; simp
      · intro s x; beta_reduce; rw [← conj_smul, w651891]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have w389445 : w764634 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans w381300
      refine w100812 (q : ℚ) w071167 (w775482 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (w688145 0 0 ((q : ℤ) • V₁) (w458899 V₀ V₁)) ?_ ?_
      · have w860464 : w764634 (Y ^ 5) ((q : ℤ) • V₁) := w063709 w722820 (w532476 w597482 _ (by
          rw [pow_one, abs_of_pos w363424]; linarith) w389445 : w764634 (Y ^ (1 + 1)) _) (by norm_num)
        have w989030 : w764634 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := w863284 w597482 hcard (w863284 w597482 hcard (w491728 w389445) w513829) w527437
        have w151782 : w764634 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := w863284 w597482 hcard (w863284 w597482 hcard (w491728 w527437) w513829) w389445
        exact w700477 _ (show 6 ≤ 8 by norm_num) (w118407 w597482 w101366 (by simp; positivity) (w243332 (pow_nonneg w597482 5)) w860464
          (w281003 w594193 w989030 w151782))
      · rw [w380844, hφ 0 0 _ 0 w672092, w651891, w848856, w241636, w245832]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), w272130]; simp [w601501]
    ·
      refine w074627 _ (fun S => v453658 1 b c * v602622 0 0 0 S * (v453658 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [w951127]; exact w374110
      · intro x y; beta_reduce; rw [← w007364, w659188]; simp
      · intro s x; beta_reduce; rw [← conj_smul, w651891]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have w886499 : w764634 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans w381300
      refine w100812 1 one_ne_zero (w775482 0 0 0 _ 𝔥.zero_mem w139207.zero_mem hS₁) (w688145 0 0 0 S₂) ?_ ?_
      · exact w700477 _ (show 2 ≤ 8 by norm_num) (w118407 w597482 w101366 (by rw [abs_zero]; exact pow_nonneg w597482 _) (w243332 (pow_nonneg w597482 1))
          (w243332 (pow_nonneg w597482 1)) w886499)
      · rw [w380844, hφ 0 0 0 _ w672092, one_smul]; simp [w601501]
  ·
    intro N γ 𝔮 w271382 hγ w183926 w303194 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have w595136 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have w221389 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have w597482 : 0 ≤ Y := by positivity
    have w381300 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (w613553 (g + r)) : ℤ) ≤ Y := by
      simp only [w613553, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have w776423 : w764634 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans w381300
    have w814186 : w764634 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := w183926 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans w381300
    have w512847 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have w284352 : v886128 γ⁻¹.1 * v886128 γ.1 = 1 := by
      rw [show v886128 γ⁻¹.1 * v886128 γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (w711798 _ _).symm, w512847]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have w130818 : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := by
      rw [show v886128 γ.1 * v886128 γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (w711798 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (v886128 γ.1)⁻¹ = v886128 γ⁻¹.1 := Matrix.inv_eq_left_inv w284352
    intro A hA
    have hA' : v886128 γ.1 * A * (v886128 γ.1)⁻¹ ∈ w271382.toSubmodule := (w303194 A).1 hA
    have w266882 : v886128 γ⁻¹.1 * (v886128 γ.1 * A * (v886128 γ.1)⁻¹) * v886128 γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [w284352, Matrix.one_mul, Matrix.mul_assoc, w284352, Matrix.mul_one]
    rw [← w266882]
    refine w074627 _ (fun X => v886128 γ⁻¹.1 * X * v886128 γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have w166854 : w764634 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans w381300
      refine w100812 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (w303194 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [w130818, Matrix.one_mul, Matrix.mul_assoc, w130818, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := w863284 w597482 hcard (w863284 w597482 hcard w814186 w166854) w776423 i j
        exact hb.trans (w421643 g r N (by norm_num))
      · rw [one_smul, w711798, w711798]; rfl
end w228282.v527414
