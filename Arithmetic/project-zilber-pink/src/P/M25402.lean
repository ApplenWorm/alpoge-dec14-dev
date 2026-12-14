module
public import P.M72183
public import P.M69774
public import P.M01095

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
namespace w175431
open w357961 w357961.w080701 w357961.w903466

theorem w976901 (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {N w875734 : ℕ} [NeZero w875734]
    (Ω : σ → ℕ) (w684006 : ∀ α, Ω α ∣ w875734) (w225238 : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (w461050 : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (w169950 : Real.log w875734 ≤ z) (w650175 : z ≤ T)
    (w859874 : σ × Fin N → w131897 → ZMod w875734) (w517135 : w369767 fun ω k => w859874 k ω) (S : σ → (w131897 → ZMod w875734) → w.A.M.F)
    (w075391 : ∀ α, Eqv (S α)) (w850081 : ∀ α X, w369767 X → (S α X).v463997 = 0)
    (hnorm : ∀ α X, w369767 X → w225675 (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, w369767 X → ∀ (Δ : Type) [Fintype Δ] (Z : w131897 → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (v156606 X (κ ∘ Z)) ⊞₂ w851296 w.A.tow058570 Z) (S α X ⊞₂ w851296 w.A.tow058570 Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, w369767 X → ∀ (Δ : Type) (Z : w131897 → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ w530770 (S α X) (w851296 w.A.tow058570 Z))
    (w346592 : ∀ α X, w369767 X → w530770 (S α X) (w851296 w.A.tow058570 (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (w282358 : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (w193930 : ∀ α P, s α P ≤ w282358 P) (w273951 : ∀ P, 0 ≤ w282358 P) :
    w228578 (w584145 Ps (fun P => w381257 Finset.univ fun k : σ × Fin N =>
             (s k.1 P).toNNReal • w851296 w.A.tow058570
               (fun ω => (((w859874 k ω).val : ZMod (P : ℕ)), (w859874 k ω).val / Ω k.1, (0 : Fin 1)))))
        (w381257 Finset.univ (fun k : σ × Fin N => S k.1 (w859874 k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1)) -
      2 * w228578 (w584145 Ps (fun P => w381257 Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • w851296 w.A.tow058570
            (fun ω => (((w859874 k ω).val : ZMod (P : ℕ)), (w859874 k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ w219224 : σ × Fin N, s w219224.1 P * Real.log P + w282358 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * w225675 (w381257 Finset.univ (fun k : σ × Fin N => S k.1 (w859874 k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • w851296 w.A.tow058570
              (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1)).w219048) ∧
    w606687 (w584145 Ps (fun P => w381257 Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • w851296 w.A.tow058570
            (fun ω => (((w859874 k ω).val : ZMod (P : ℕ)), (w859874 k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (w282358 P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have w735590 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, w875734 = Ω k.1 * (w875734 / Ω k.1) := fun k => (Nat.mul_div_cancel' (w684006 k.1)).symm
  have w961853 : ∀ k : σ × Fin N, NeZero (w875734 / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos w875734) (w684006 k.1)) (w225238 k.1))⟩
  have w732638 : w584145 Ps (fun P => w381257 Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • w851296 w.A.tow058570
        (fun ω => (((w859874 k ω).val : ZMod (P : ℕ)), (w859874 k ω).val / Ω k.1, (0 : Fin 1)))) =
      w113696 w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => w875734 / Ω k.1) Ps w859874
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [w113696, w392675]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact w750128 _ _ (hqv k) (w859874 k)
  have hlt : ∀ (α : σ) (x : ZMod w875734), x.val / Ω α < w875734 / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (w684006 α) (ZMod.val_lt x)
  have w206351 : ∀ (X : w131897 → ZMod w875734) (α : σ), w851296 w.A.tow058570 (fun ω => (X ω).val / Ω α) =
      w851296 w.A.tow058570 (w659160 (Ω α) (w875734 / Ω α) X) := by
    intro X α
    apply w715882
    · intro ω ω' h
      simp only [w659160] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [w659160, h]
  have w786843 : w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1) =
      w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => w659160 (Ω k.1) (w875734 / Ω k.1) (w859874 k) ω) := by
    apply w715882
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [w659160] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (w859874 k ω)), ZMod.val_cast_of_lt (hlt k.1 (w859874 k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [w659160, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have w011886 : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have w068374 : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have w828013 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ w857782
      have w858070 : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    have w944431 : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) w735590.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    have key := w422803 w (σ := σ × Fin N) (q := fun _ => w875734) (Ω := fun k => Ω k.1)
      (v := fun k => w875734 / Ω k.1) hqv (fun k => S k.1) (fun k => w075391 k.1)
      (fun k X hX => w850081 k.1 X hX) w517135 Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (w282358 P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (w193930 k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have w190203 : (0 : ℝ) < (w875734 : ℝ) := by exact_mod_cast NeZero.pos w875734
        rw [Real.log_mul hP0.ne' w190203.ne']
        linarith [w011886 P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [w461050 k.1, pow_pos w735590 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos w735590 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := w461050 k.1)
      (by
        rw [inv_le_comm₀ (pow_pos w735590 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ w857782 (by norm_num))
      (fun k => hnorm k.1 (w859874 k) (w684230 w517135 k))
      (fun P hP k Δ _ Z κ w418712 w820612 hH hκ => hshift k.1 (w859874 k) (w684230 w517135 k) Δ Z κ w418712 w820612
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (w011886 P hP) (Nat.cast_nonneg _)) w068374))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z w820612 hH => hpos k.1 (w859874 k) (w684230 w517135 k) Δ Z w820612 (le_trans hH w944431))
      (fun k => by
        rw [← w206351]
        exact w346592 k.1 (w859874 k) (w684230 w517135 k))
    have e1 : w381257 Finset.univ (fun k : σ × Fin N => S k.1 (w859874 k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1) =
        w381257 Finset.univ (fun k : σ × Fin N => S k.1 (w859874 k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • w851296 w.A.tow058570
          (fun ω (k : σ × Fin N) => w659160 (Ω k.1) (w875734 / Ω k.1) (w859874 k) ω) := by
      rw [w786843]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • w851296 w.A.tow058570
          (fun ω (k : σ × Fin N) => w659160 (Ω k.1) (w875734 / Ω k.1) (w859874 k) ω) := by
      rw [w786843]
    rw [w732638, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (w273951 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [w732638]
    exact w490519 w (σ := σ × Fin N) (q := fun _ => w875734) (Ω := fun k => Ω k.1)
      (v := fun k => w875734 / Ω k.1) hqv w517135 Ps (fun P k => (s k.1 P).toNNReal) w282358
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact w193930 k.1 P) (fun k => w169950)

end w175431
end w883580
