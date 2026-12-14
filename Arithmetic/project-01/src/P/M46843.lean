import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M29784
import P.M15561
import P.M60682
import P.M57335

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w892023 w217432
noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : w811617 n → k} {a a' b b' : w811617 n}

theorem w869264 {e : w340002 →+* ℂ} {Ω c} {E : ℚ → w340002} {θ : w811617 n → w340002} (h : w558391 e Ω c E θ) : w392597 E θ :=
  ⟨w702885.v074346 e.injective (RingHom.id _) (w363707.w953991 h) (by
    simpa only [h.ex, ← h.w456816] using w603196 h.sg (r := 2) two_ne_zero), w363707.w918580 h⟩

theorem w392597.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : w811617 n → R} {c : k} (c₀ : c ≠ 0)
    (h : w392597 (fun t => f (E t)) fun a => c * f (θ a)) : w392597 (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨w702885.v074346 i φ c₀ h.w178655, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : w529675 n 2, E (w419095 (w837989 b) (∑ j, a j)) * ∏ i, θ (a i + w837989 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.w833144 a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem w910822 (h : w702885 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (w938414.w662204 h _ t).1, ← w136695.w289849 h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem w574510 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem w651876 (h : w702885 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ w829584 n) :
    ∃ (c : w529675 n m) (t : ℚ), θ a = E t * θ (w837989 c) := by
  obtain ⟨c, e⟩ := w938414.w831976 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (w837989 c) a).symm).trans (h.w443008 _ _ e)⟩

theorem w896727 (h : w392597 E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : w529675 n m → w529675 n 2 → w529675 n m) (w : w529675 n m → w529675 n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (w837989 t) ^ 4 = ∑ b, E (w t b) * (θ (w837989 (s t b)) * θ (w837989 b) ^ 3) := by
  choose s w e using fun (x : w529675 n m) (b : w529675 n 2) =>
    w651876 h.w178655 z (a := 2 • w837989 x + w837989 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (w136695.w454351 z x) 2) (w938414.up d (w136695.w454351 two_ne_zero b)))
  refine ⟨s, fun t b => w419095 (w837989 b) (2 • w837989 t) + w t b, fun t => ?_⟩
  have := h.w833144 ![2 • w837989 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • w837989 t, 0, 0, 0] : Fin 4 → w811617 n) j = 2 • w837989 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • w837989 t = w837989 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.w178655.even,
    show 2 • w837989 t - w837989 t = w837989 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.w178655.add]
  ring

theorem w717375 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem w858581 {K T : Type} [Field K] [Fintype T] {X : T → K} {a : w529675 n 2 → K}
    {s : T → w529675 n 2 → T} {w : T → w529675 n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨w717375 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using w717375 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem w974038 (a : w811617 n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ w829584 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have w314287 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ w829584 n := w136695.w230604.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 w314287, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem w392597.le (h : w392597 E θ) (v : AbsoluteValue k ℝ) (a : w811617 n) :
    (∃ b : w529675 n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (w837989 b))) ∧
      (IsNonarchimedean v → ∃ b : w529675 n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (w837989 b))) := by
  obtain ⟨N, z, l⟩ := w974038 a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := w896727 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := w651876 h.w178655 z' (w938414.up (dvd_mul_left N 2) l)
  have := w858581 (X := fun t => θ (w837989 t)) (a := fun b => θ (w837989 b)) e v
    (fun t b => w574510 v (w910822 h.w178655 _)) c
  rwa [u, mul_left_comm, map_mul, w574510 v (w910822 h.w178655 _), one_mul]

theorem w276866 (h : w392597 E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → w811617 n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ w829584 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.w833144 fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨w837989 b, w136695.w454351 two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem w392597.v657442 (h : w392597 E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : w313887 fun b : w529675 n r => θ (w837989 b) ≠ 0) : w467740 θ := by
  let P : w811617 n → Prop := fun a => ∃ b, 2 • b ∈ w829584 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have w582664 : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, w838305⟩ ⟨y, w223984, y2⟩
    obtain ⟨b, w747348, w583709⟩ := w276866 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [w838305, w838305, y2, (h.w178655.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem w223984 x1) w747348
    · convert w583709 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ w829584 n → ∃ b, 4 • b ∈ w829584 n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := w938414.w831976 z (w938414.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨w837989 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ w582664 (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ w829584 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have w182631 : ∀ {b}, 4 • b ∈ w829584 n → P b := fun {b} l => by
    obtain ⟨x, x1, w838305⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert w582664 (w582664 (p0 w838305) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 w838305) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, w838305⟩
    have := w276866 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [w838305, f2, (h.w178655.even _).trans_ne f2, f2]) 0
    convert w582664 (w182631 (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end w357067.K

end
