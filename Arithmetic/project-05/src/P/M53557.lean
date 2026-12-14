import P.M72649
import P.M16494
import P.M22267

section

open w403962.v050459
namespace w595962

open w313156 w277889

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem w429577 (e : ℕ → ℕ) (g : ℕ) : w586307 g ∣ w474959 e g :=
  dvd_mul_left _ _

theorem w796635 (h : w299671 e C) :
    w528229 (w474959 e) fun g => w996782 e C g (w474959 e g) := fun g =>
  have z : w474959 e g ≠ 0 :=
    mul_ne_zero (w681018 e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((w117689 g).mul_right _).mul_right _,
    w715496 h z (dvd_mul_right _ _)⟩

theorem w652980 (he : Computable e) : Computable (w474959 e) := by
  have h : Computable fun g => w748248 g 2 := w775731.comp .id (.const 2)
  have h' : Computable w586307 := by
    unfold w586307
    exact w470174.w912365 (.const 2) (w470174.w910520
      (w470174.w912365 (by fun_prop) h))
  unfold w474959
  exact w470174.w912365 (w388391 he) h'

theorem w451781 (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => w996782 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => w555874 e x.1 := (w435228 he).comp .fst
  have h₂ : Computable fun g => w023460 (w211005 g (M g) (4 * (g + 1).factorial)) :=
    w993052.comp (w549644 .id hM (by fun_prop))
  exact w470174.w760388 (w470174.w912365
    (w470174.w912365 h₁ (w470174.w760388 (h₂.comp .fst)
    (.const 1))) .snd)
    (w470174.w233243 (w470174.w223731
      (w470174.w580405 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end w595962

end

section

open w403962.w732699
namespace w595962

open w439130.w611278 NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem w334906 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : v892385 (Fin g) M) :
    w667951 M Ω b = w244397 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * w071700 M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : w903786 (w680086 b).1 = x :=
    funext fun i => by simp [hx, w903786, w680086]
  have h₂ : w903786 (w680086 b).2 = y :=
    funext fun i => by simp [hy, w903786, w680086]
  have h₃ : w244397 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = w244397 (x ⬝ᵥ y) := by
    rw [w244397, w244397, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [w071700, w498431, w798998, w635763, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, w244397, w244397, w244397,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem w888475 {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem w644027.w191294 (z : w644027 g M L) (hM : M ≠ 0) :
    ∃ y, w046480 z.i (w667951 M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.w799957
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, w888475 (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [w334906 z.w499241.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, w244397, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem w550484 (h : w566884) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : w644027 g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.w191294 (by omega)
  exact e ▸ (hC _ _ z.w499241 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem w807902 (h : w566884) : ∃ M C, w528229 M C := by
  choose M hM w376869 C hC using fun g => w550484 h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, w376869 g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (w441119 L),
    g.cast_nonneg (α := ℝ)]

theorem w527714 (h : w566884) :
    w791771 ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, w491250 g M d k D A := by
  obtain ⟨M, C, h⟩ := w807902 h
  obtain ⟨D, -, p⟩ := w427358
  exact ⟨w877986 w013556 h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end w595962

end
