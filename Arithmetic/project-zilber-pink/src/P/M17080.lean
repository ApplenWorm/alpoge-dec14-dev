module
public import P.M07097
public import P.M39329
public import P.M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w072085
open w904492 w322504 w903466
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem v720589 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have w713276 : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty w713276 (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure w527648 (M : w322504.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  w472858 : w327685 x₀ R
  w318804 : w327685 x' R
  w212942 : w327685 x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace w527648
variable (T : w527648 M)

def v259673 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem w496228 (v : Fin 3) : (v259673 K v).det ≠ 0 := by
  fin_cases v <;> simp [v259673, Matrix.det_fin_two]

theorem w248646 : Pairwise fun v w => v259673 K v 0 0 * v259673 K w 0 1 ≠ v259673 K v 0 1 * v259673 K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [v259673] at hvw ⊢

theorem w706488 (v : Fin 3) : w327685 (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.w472858, T.w318804, T.w212942]

def v319415 : v999155 M 3 := ⟨v259673 K, w496228, w248646, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.w706488⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem w894628 : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem w145614 : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem w863486 : T.v319415.w492462 = 3 * T.R := by
  simp [v999155.w492462, v319415]

theorem w960625 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem w575831 : T.x₀.v463997 + T.x'.v463997 = 0 := by
  have h : T.x₀.w880964 T.x' := w560912.w750518 dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.w472858.1 a, T.w318804.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.v463997]
  ring

theorem w426811 (e : ℕ) (y : Fin e → M.W) (i : Fin e) : v089970 M.W (w741098 (v259673 K 1) e) y i = y i.rev := by
  rw [w830422, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [w741098, v259673, w881701, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [w741098, v259673, w881701, coeff_X_pow, this]
  · simp

theorem w512252 (e : ℕ) : w786356 K e * w741098 (v259673 K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [w786356, w741098, v259673, w881701, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem w580239 (e : ℕ) : T.v319415.w915440 e ≤ w380327 T.A T.A' T.P e T.R := by
  have w573381 : ∀ v, T.v319415.w915440 e ≤ (w264436 fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (w741098 (v259673 K v) e) := fun v => iInf_le _ v
  have h0 : w741098 (v259673 K 0) e = 1 := by
    ext i j
    simp [w741098, v259673, w881701, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [v747052.Sub.v186788]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := v747052.Sub.v501117.1 (v747052.Sub.v186788.1 (w573381 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := v747052.Sub.v501117.1 (v747052.Sub.v186788.1 (w573381 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := v747052.Sub.v501117.1 (v747052.Sub.v186788.1 (w573381 2) hf)
  rw [h0, v834731] at e₀
  subst e₀
  refine v747052.Sub.v695908.2 ⟨(w380618 _ _).2 fun i => v747052.Sub.v695908.2 ⟨(w380618 _ _).1 h₀ i, ?_⟩,
    v747052.Sub.v205885.2 ?_⟩
  · have h := (w380618 _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, w426811]
    exact h
  · rw [← e₂, ← w963817, w512252, v834731]
    refine (w380618 _ _).2 fun j => ?_
    have h := (w380618 _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def v345744 (s d : ℕ) : ℝ := w553964 (T.P (T.R - s)) - w553964 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem w643934 (s d : ℕ) : 0 ≤ T.v345744 s d := sub_nonneg.2 (w168669 (w589963 _ _))

def w673381 (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, w553964 (T.x₁.step ((3 * T.R : ℕ) - j)) - w553964 (T.v319415.w915440 e)

theorem w314788 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.w673381 e := by
  have h0 : T.v319415.w915440 e = ⊥ :=
    eq_bot_iff.2 ((T.w580239 e).trans (w503750 (fun i hi => T.w960625 he hi) _).le)
  rw [w673381, h0, w629957, sub_zero]
  exact Finset.sum_nonneg fun _ _ => w847496 _

theorem w445333 (t : ℕ) : ∑ s ∈ Finset.range t, T.v345744 s (t - s) ≤ T.w673381 (2 * T.R + t) := by
  have hS := w705260 T.w894628 T.w145614 (P := T.P) (e := 2 * T.R)
    (fun i hi => T.w960625 le_rfl hi) t (T.R : ℤ)
  have hG := w168669 (T.w580239 (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, w553964 (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), w553964 (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => w847496 _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [v345744, w673381, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem w815246 {z : M.F} {ρ : ℕ} (hz : w327685 z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), w553964 (z.step (ρ - j)) =
      (w225675 z ^ 2 + (2 * ρ + 1) * z.v463997 + ρ * (ρ + 1) * M.v296260) / 2 := by
  let D : v999155 M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.w492462 = ρ := by simp [v999155.w492462, D]
  have h2 : ∀ e, w553964 (D.w915440 e) = ∑ j ∈ Finset.range e, w553964 (z.step (ρ - j)) := fun e => by
    rw [D.w933723 hq, w781495 D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.w492462), w553964 (D.w915440 (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.w584842 hq, w781495 D _ hq, hR]
      simp [D]

theorem w021743 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.w673381 (e + 1) = (w225675 T.x₁ ^ 2 - w225675 (T.v319415.v565840.v892529 q) ^ 2) / 2 := by
  have h1 := w815246 (T.w212942.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.v319415.w584842 hq
  rw [T.w863486] at h2
  have hm : ∑ v, (T.v319415.z v).v463997 = T.x₁.v463997 := by
    rw [Fin.sum_univ_three]
    show T.x₀.v463997 + T.x'.v463997 + T.x₁.v463997 = _
    linarith [T.w575831]
  simp only [w673381, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem w610321 {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.v345744 (s₀ + a) (u + 1) ≤ (w225675 T.x₁ ^ 2 - w225675 (T.v319415.v565840.v892529 q) ^ 2) / 2 := by
  refine v720589 T.w643934 hW hT ?_
  rw [← T.w021743 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.w314788 (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.w445333 (t + 1)).trans_eq (by rw [add_assoc])

end w527648
end w357961.w080701.w072085
