module

public import P.M32970
public import P.M97308

@[expose] public section

open Finset

namespace w357961.v816579.v179275

variable {X Y R A B A' B' : Type}

def v629579 [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def v606587 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ w951961, ∑ i₂₃, ∑ w081904, ∑ w499664, (T 0 (x 0) w951961 w081904 : ℤ) * (T 1 (x 1) w951961 w499664 : ℤ) *
    (T 2 (x 2) i₂₃ w499664 : ℤ) * (T 3 (x 3) i₂₃ w081904 : ℤ)

theorem w164313 {N : ℕ} (t : w737099 N) (x : Fin 4 → Fin (2 ^ N)) :
    t.v080867 x = v606587 t.table x / 2 ^ t.h := by
  simp [w737099.v080867, v606587]

theorem w833474 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |v606587 T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ Fintype.card ι * c := fun f c h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans (by simp))
  unfold v606587
  refine (key _ _ fun _ => key _ _ fun _ => key _ _ fun _ => key _ 1 fun _ => ?_).trans_eq
    (by push_cast; ring)
  simp only [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

private theorem w632037 [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e)
    (f : A' → ℤ) (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ f h fun _ => rfl).symm

private theorem w509140 [Fintype A] [Fintype B] [Fintype B']
    (T : Fin 4 → X → A → B → SignType) {e : B → B'} (he : Function.Injective e) :
    v606587 (fun v x i => Function.extend e (T v x i) 0) = v606587 T := by
  funext x
  simp only [v606587]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [w632037 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  refine sum_congr rfl fun k _ => ?_
  rw [w632037 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  simp [he.extend_apply]

private theorem w385872 [Fintype A] [Fintype A'] [Fintype B]
    (T : Fin 4 → X → A → B → SignType) {e : A → A'} (he : Function.Injective e) :
    v606587 (fun v x => Function.extend e (T v x) 0) = v606587 T := by
  funext x
  simp only [v606587]
  rw [w632037 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  refine sum_congr rfl fun i _ => ?_
  rw [w632037 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  simp [he.extend_apply]

def w774392 (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = v606587 T

theorem w585360 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    w774392 N (v606587 T) := by
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((w385872 _ eA.injective).trans
    (w509140 T eB.injective)).symm⟩

theorem w774392.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : w774392 N f) (hN : N ≤ N') :
    w774392 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact w585360 T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem w774392.v121055 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : w774392 N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : w774392 N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [v606587, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

def w031083 (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, w774392 N (f i)) ∧
    ∀ x, |θ * v629579 x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem w031083.w891857 (h : w031083 (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ w746401 n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, w513829, hf, w512847⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → w737099 n := fun i => ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, w513829, t ∘ (Fintype.equivFin ι).symm, Z, fun x => ?_⟩
  have := w512847 x
  rw [← (Fintype.equivFin ι).symm.sum_comp] at this
  simpa [w164313, t, hT, v629579, w747749] using this

private theorem w259991 [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ))
      = v629579 x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · rw [v629579, if_congr (and_congr eq_comm eq_comm) rfl rfl]
    by_cases h2 : x 2 = x 0 <;> by_cases h3 : x 3 = x 1 <;> simp [Fin.prod_univ_four, h2, h3]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp [Fin.prod_univ_four, h0, h1] at hab ⊢

theorem w031083.v758983 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : w031083 X N J θ acc) (e : Y ≃ X × R) :
    w031083 Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, w513829, hf, w512847⟩ := h
  let s (a : R × R) (v : Fin 4) (r : R) : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).1
  let p2 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).2
  refine ⟨ι × (R × R), inferInstance, fun ia y => (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia => hh ia.1, fun y => v629579 (p2 y) * Z (p1 y), ?_,
    fun ia => (hf ia.1).v121055 (fun v y => s ia.2 v (e y).2) fun y => (e y).1, fun y => ?_⟩
  · push_cast [Fintype.card_prod, sq]; gcongr
  have hc : (v629579 y : ℝ) = v629579 (p2 y) * v629579 (p1 y) := by
    simp only [v629579, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  have key : ∑ ia : ι × (R × R), (((∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y) : ℤ) : ℝ) /
      2 ^ hh ia.1 = v629579 (p2 y) * ∑ i, (f i (p1 y) : ℝ) / 2 ^ hh i := by
    rw [Fintype.sum_prod_type, mul_sum, ← w259991 (p2 y)]
    push_cast [s, sum_mul, mul_div_assoc]
    rfl
  have h1 : |(v629579 (p2 y) : ℝ)| ≤ 1 := by unfold v629579; split_ifs <;> simp
  rw [key, hc]
  exact Eq.trans_le (by rw [← abs_mul]; push_cast; congr 1; ring)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (w512847 (p1 y)))

end w357961.v816579.v179275
