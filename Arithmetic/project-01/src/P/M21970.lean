import P.M52151
import P.M79515

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w685001

open w242173.K.w561525

open private w050362 w115807 w057115 from P.M79515

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w393590 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem w823043 {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def w718459 (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (v422919 N) fun l l' => by rw [v422919, w240570, smul_add, v422919, v422919]).range

theorem w296547 (b : w529675 (Fin g) N) : v749107 b ∈ w718459 g N := ⟨up b, (w971033 b).symm⟩

theorem w325004 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : w529675 (Fin g) 2) : (2 : ℝ)⁻¹ • v749107 p ∈ w718459 g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, v422919, w586524, w971033, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem w446195 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : w529675 (Fin g) 2) : v749107 p ∈ w718459 g N := by
  rw [show v749107 p = (2 : ℝ)⁻¹ • v749107 p + (2 : ℝ)⁻¹ • v749107 p by module]
  exact add_mem (w325004 N₀ hN p) (w325004 N₀ hN p)

theorem v412643 (h : w421579 Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ w718459 g N) :
    ∃ (u : ℂ) (r : w529675 (Fin g) N), IsOfFinOrder u ∧ ∀ a, v159054 1 β (w385834 Ω) a = u * v779970 N Ω a r :=
  hβ.elim fun l e => e ▸ w519711 h N₀ l

theorem w043550 (h : w421579 Ω) : ∃ c : w529675 (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (v159054 1 i (w385834 Ω) x ^ 2 * v159054 1 j (w385834 Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (v749107 b) i) * (v159054 1 (i + j + v749107 b) (w385834 Ω) (x + y) *
        v159054 1 (i - j + v749107 b) (w385834 Ω) (x - y) * v159054 1 (v749107 b) (w385834 Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := w050362 h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, w932225, w932225] at e
  simp only [v159054, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (v749107 b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (v749107 b) i) *
        (ex (sym (i + j + v749107 b) (x + y)) * ex (sym (i - j + v749107 b) (x - y)) * ex (sym (v749107 b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [w129431, w985354, ← w129431, w129431]
    simp only [w313575, Complex.ofReal_zero, w287139, one_pow, mul_one, ← w958366]
    congr 1
    simp only [sub_eq_add_neg, w728276, w668331, w985354, minus, w542873]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem w316035 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : w529675 (Fin g) N → w529675 (Fin g) N,
    (∀ b, v779970 N Ω 0 (w b) ≠ 0) ∧ ∀ b : w529675 (Fin g) N × w529675 (Fin g) N, ∃ (u : w529675 (Fin g) 2 → ℂ)
      (t : _ → (w529675 (Fin g) N × w529675 (Fin g) N) × w529675 (Fin g) N × w529675 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (v779970 N Ω (x + y) b.1 * v779970 N Ω 0 (w b.1) * (v779970 N Ω (x - y) b.2 * v779970 N Ω 0 (w b.2))) =
        ∑ d, u d * (v779970 N Ω y (t d).1.1 * v779970 N Ω y (t d).1.2 *
          (v779970 N Ω x (t d).2.1 * v779970 N Ω x (t d).2.2)) := by
  have mem := w296547 (g := g) (N := N)
  have w755921 := w325004 (g := g) N₀ hN
  have two := w446195 (g := g) N₀ hN
  choose p hp using fun b : w529675 (Fin g) N => w057115 h (v749107 b)
  choose v w w573381 e using fun b => v412643 h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : w385834 Ω (v749107 b + v749107 (p b)) = v b * v779970 N Ω 0 (w b) := by simpa [v159054, sym, w287139] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (w573381 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := w115807 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ w718459 g N, v749107 b₁ + v749107 b₂ + (v749107 b₁ + v749107 (p b₁)) + (v749107 b₂ + v749107 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (w755921 (p b₁)) (w755921 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ w718459 g N) (d : w529675 (Fin g) 2) : β - σ + v749107 d ∈ w718459 g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => v412643 h N₀ (shift (mem b₁) d)
  choose w188269 r₂ f₂ e₂ using fun d => v412643 h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => v412643 h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => v412643 h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ w718459 g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (v749107 d) σ)) * (u₁ d * w188269 d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((w784501 (c d)).mul (w621923 (w221882 d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← w791820 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem w107580 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : w529675 (Fin g) N × w529675 (Fin g) N) :
    ∃ (v : w529675 (Fin g) 2 → ℂ) (r : w529675 (Fin g) 2 → (w529675 (Fin g) N × w529675 (Fin g) N) × w529675 (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (v779970 N Ω x t.1 ^ 2 * v779970 N Ω y t.2 ^ 2) =
        ∑ d, v d * (v779970 N Ω (x + y) (r d).1.1 * v779970 N Ω (x - y) (r d).1.2 * v779970 N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := w043550 h
  have two := w446195 (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => v412643 h N₀ (add_mem (add_mem (w296547 t.1) (w296547 t.2)) (two d))
  choose w188269 r₂ f₂ e₂ using fun d => v412643 h N₀ (add_mem (sub_mem (w296547 t.1) (w296547 t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => v412643 h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (v749107 d) (v749107 t.1)) * (u₁ d * w188269 d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((w784501 (c d)).mul
      (w621923 (w221882 d) (w221882 t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [w791820 h, w791820 h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end w685001

open w685001 in
theorem w881236 : v105724 := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := w316035 h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r w573381 w012822 using w107580 h N₀ dvd_rfl
  have val (b) : v779970 4 Ω 0 b = κ * algebraMap w340002 ℂ (o b) := congrFun hκ b
  choose o' ho' w892538 using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ w296032 using fun a d => w393590 (algebraMap w340002 ℂ) (hu a d)
  choose η hη w027006 using fun s d => w393590 (algebraMap w340002 ℂ) (w573381 s d)
  have inv (b) : algebraMap w340002 ℂ (o (w b)) * algebraMap w340002 ℂ (o' b) = m := by rw [← map_mul, w892538, map_natCast]
  have w834791 (b : V (Fin G)) (i) : w632358 Ω b i = v779970 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap w340002 ℂ
  have w942729 (q : w340002) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * w632358 Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [w823043]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [w834791, smul_add, smul_sub, w942729, map_mul, w296032, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (v779970 4 Ω X (t a d).2.1 *
        v779970 4 Ω X (t a d).2.2 * (v779970 4 Ω Y (t a d).1.1 * v779970 4 Ω Y (t a d).1.2)) = u a d *
          (v779970 4 Ω Y (t a d).1.1 * v779970 4 Ω Y (t a d).1.2 * (v779970 4 Ω X (t a d).2.1 * v779970 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * v779970 4 Ω (X + Y) a.1 * v779970 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * v779970 4 Ω (X + Y) a.1 * v779970 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [w823043]
    have e := w012822 s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [w834791, smul_add, smul_sub, w942729, map_mul, map_pow, w027006]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (v779970 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * v779970 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (v779970 4 Ω (X + Y) (r s d).1.1 * v779970 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end w595962.v274497
