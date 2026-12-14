import P.M05259

noncomputable section

open Set

namespace w439130.v518328

open w705092 w705092.Cone w705092.v746865
open w772194 (w142498 w685947)

theorem w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v := Finset.sum_nonneg fun _ _ => by positivity

theorem w392343 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ w142498 v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem w066528 {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : w142498 v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem w366513 {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, w142498 v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => w066528 v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem v939105 (φ : w703009 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [w703009.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem v855644 (φ : w703009 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [w703009.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  simp only [w703009.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem v422543 (φ : w703009 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← v939105 φ hs hs', mul_inv_cancel₀ h₀, v511997]; exact one_ne_zero)

theorem w584023 {ι : Type} [Fintype ι] (φ : w703009 R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < w142498 (φ.v821038 w) :=
  (pow_pos (norm_pos_iff.2 (v422543 φ hs hs' h₀)) 2).trans_le (w392343 (φ.v821038 w) i)

theorem w884202 (A : w712604 k K n) (P : v056680 K) (a : Fin A.N → Fin n → ℕ) {U : w166840 (w703009 R) n}
    (c M s r : ℕ) (real : w126579 U A.v932159 A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * w569275 A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * w569275 A a b₀)⁻¹ ∈ R)
    (w644953 : A.σ b₀ ^ c * w569275 A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), w685947 k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * w569275 A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.v832321 (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.w483221 _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (w703009.val q), ⟨fun O σ hσ => ((real.w998366 q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.w023062.2.nonempty
    exact v422543 x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := w584023 φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ w142498 (φ.v821038 (P.w 1)) := by simpa [w703009.v821038, one, v511997] using w392343 (φ.v821038 (P.w 1)) l₀
  have w855389 := w584023 φ (w := fun b => A.σ b ^ c * w569275 A a b) b₀ (hω b₀) inv w644953
  have N₄ := w584610 (φ.v821038 (P.w 4))
  have w734871 := w584610 (φ.v821038 A.v932159)
  have sum : w142498 (φ.v821038 (A.w ∘ A.o)) = 1 + w142498 (φ.v821038 A.v932159) := by
    simp only [w142498, w703009.v821038, Fin.sum_univ_succ, Function.comp, A.one, v511997, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := w366513 (φ.v821038 (P.w 0))
  obtain ⟨i, hi⟩ := w366513 (φ.v821038 (A.w ∘ A.o))
  rw [sum] at hi
  have w002935 := w066528 (φ.v821038 fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * w569275 A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := w142498 (φ.v821038 fun b => A.σ b ^ c * w569275 A a b) ^ M * (1 + w142498 (φ.v821038 (P.w 4))) ^ r) fun y => by
      rw [w703009.v821038, v939105 φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), v855644 φ (hω _), v855644 φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (w392343 (φ.v821038 fun b => A.σ b ^ c * w569275 A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((w392343 (φ.v821038 (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) w002935 (w584610 _) (by positivity))
  rw [v939105 φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), v939105 φ (R.pow_mem (hw 0 _).1 _) hq,
    v855644 φ (hw 0 _).1, v855644 φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = w142498 (φ.v821038 fun b => A.σ b ^ c * w569275 A a b) ^ M *
      (1 + w142498 (φ.v821038 (P.w 4))) ^ r * w142498 (φ.v821038 (P.w 1)) ^ s /
        (w142498 (φ.v821038 (P.w 0)) ^ s * (1 + w142498 (φ.v821038 A.v932159)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, v847804, v056680.v456095, v056680.w641148, w166840.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end w439130.v518328
