module
public import P.M52602
import P.M91228
import P.M89372

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w351061 Finset
open w938098

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem w230241 {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    w484953 g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold w484953
  have w667311 := w377493
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have w911673 : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at w911673 ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have w262360 : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have w462571 : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hA : (2 * (g : ℝ) ^ 3 + 2 * g ^ 2 + 2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hB : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hC : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2) ≤
        (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) := by gcongr
    have hpos : (0 : ℝ) ≤ ((g : ℝ) + 2) ^ 5 := by positivity
    nlinarith

private theorem w458909 (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [w552000]

private theorem w146209 (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [w552000]

private theorem w996192 (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem w635973 (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [w552000]

private theorem w961557 (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [w552000]

private theorem w229109 {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := w602686 (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w433808 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) {ι : Type} [Fintype ι]
    {t y : K} (w592256 : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (w534096 : 0 ≤ Hc)
    (w199583 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, v208099 F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (w627885 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (w076856 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (w515585 : ∀ j, ht (E.coeff j) ≤ Hc) :
    v208099 F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have w048693 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have w968811 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast w048693
  refine w645148 (w952110 w592256 (by omega) hH w534096 f hf P hP w627885 E w076856 hE w515585) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := w048693
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := w941832 hg2 hc hH w534096 w199583
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.v185394 → v566686 F K}

private theorem w807826 (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have w262360 : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem w913368 (hG : w439130.V.w618655.w767388 G) (hS : v686540 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.v185394) :
    v208099 F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := w282643 hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.w119525 a.1
    omega
  have key := w433808 hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (w807826 (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => w996192 _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [v354052.s] using key

private theorem w698813 (hG : w439130.V.w618655.w767388 G) (hS : v686540 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.v185394) (a b : Fin (𝓑.m + 1)) :
    v208099 F 𝓑.t y (G 1) (G 1 * (1 + H)) (w817329 𝓑 e a b) := by
  have hH : 0 ≤ H := w282643 hS
  have hm0 : 𝓑.m = 0 := by have := w943748 hS; omega
  have w143865 : Fintype.card 𝓑.v185394 = 0 := w324565 hS
  have he0 : e = 0 := by omega
  subst he0
  have w076856 : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have w400209 : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := w521409 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) w076856 w400209
    (fun j => (w961557 _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : w817329 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [w817329]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have w417284 : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine w645148 key (by omega) ?_
  have w491648 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have w434411 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := w904532 hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have w667311 := w377493
  have w826130 : (27 : ℝ) ≤ G 1 := by exact_mod_cast w417284
  nlinarith

private theorem w897191 (hG : w439130.V.w618655.w767388 G) (hS : v686540 𝓑 P₀ y g H) (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.v185394) (a b : Fin (𝓑.m + 1)) :
    v208099 F 𝓑.t y (G g) (G g * (1 + H)) (w817329 𝓑 e a b) := by
  have hH : 0 ≤ H := w282643 hS
  have hm : 𝓑.m + 1 ≤ g := w943748 hS
  have hn : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have w082605 : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact w262360
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have w203211 : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have w503084 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have w998727 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with w069535
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) w998727
  have w534096 : 0 ≤ Hc := by rw [w069535]; linarith
  have w199583 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have w861252 : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have w515585 : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (w961557 _ j).trans ((w229109 (he.trans hn)).trans (by rw [w069535]; linarith))
  have w076856 : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have w400209 : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := w433808 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH w534096 w199583 (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (w458909 _ j).trans (w904532 hS l b a e)) (C (e : F) - X) w076856 w400209 w515585
  have heq : w817329 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [w817329, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem w385533 (hG : w439130.V.w618655.w767388 G) (hS : v686540 𝓑 P₀ y g H)
    (hq : ∀ j, w712604 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.v185394) : v208099 F 𝓑.t y (G g) (G g * (1 + H)) (w363733 𝓑 q j) := by
  have hH : 0 ≤ H := w282643 hS
  have hn : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have w262360 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w534096 : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ w262360
      nlinarith
    nlinarith
  have key := w433808 hG (ι := 𝓑.v185394) 𝓑.transcendental hg2 hn hH w534096 hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (w733991 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.w119525 a.1
      omega))
    (fun a i => (w146209 _ _ _).trans (w898185 hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using w534096)
  have heq : w363733 𝓑 q j = (∑ a, aeval 𝓑.t (C (w733991 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [w363733, v354052.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem w584760 (hG : w439130.V.w618655.w767388 G) (hS : v686540 𝓑 P₀ y g H)
    (hq : ∀ j, w712604 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.v185394) : v208099 F 𝓑.t y (G g) (G g * (1 + H)) (w460427 𝓑 q j) := by
  have hH : 0 ≤ H := w282643 hS
  have hm : 𝓑.m + 1 ≤ g := w943748 hS
  have w573381 : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (v080867 (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := w433808 hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (w807826 (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (v080867 (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (w458909 _ i).trans (w573381 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (v080867 (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (w635973 _ i).trans (w573381 _ (Or.inl rfl)))
  have heq : w460427 𝓑 q j = (∑ l, aeval 𝓑.t (C (v080867 (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (v080867 (q j) 𝓑.t)) := by
    simp [w460427, aeval_C]
  rw [heq]
  exact key

private theorem w926912 {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := w097610 hg

end Cases

theorem w953412 : w641621 := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := w943748 hS
  have hH : 0 ≤ H := w282643 hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have w048693 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have w968811 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast w048693
  have w839725 : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := w048693
  have w385406 : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.v185394 with w910356
  set L := Real.log ((g : ℝ) + 1) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let w271615 : Finset K := {𝓑.t}
  let w037979 : Finset K := univ.image 𝓑.ω
  let w815384 : Finset K := univ.image 𝓑.dual
  let w207340 : Finset K := univ.image 𝓑.s
  let w941695 : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => w817329 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := w271615 ∪ w037979 ∪ w815384 ∪ w207340 ∪ w941695
  let w479701 : Finset F := ((univ : Finset 𝓑.v185394) ×ˢ fs).image (fun p => v080867 (q p.1) p.2)
  let w386335 : Finset F :=
    (univ : Finset (𝓑.v185394 × 𝓑.v185394)).image (fun p => w733991 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.v185394)).image
    (fun p : ℕ × 𝓑.v185394 => ((p.1 : F) - v080867 (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - v080867 (q j) 𝓑.t))
  let w985579 : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - v080867 (q j) 𝓑.t))⁻¹)
  let cs : Finset F := w479701 ∪ w386335 ∪ diffs ∪ prods ∪ w985579
  let w656304 : Finset K := univ.image (w363733 𝓑 q)
  let w000157 : Finset K := univ.image (w460427 𝓑 q)
  let Γ : Finset K := fs ∪ w656304 ∪ w000157 ∪ cs.image (algebraMap F K)
  have w328377 : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = w817329 𝓑 e a b := by
    intro f hf
    rcases mem_union.1 hf with hf | hF
    · rcases mem_union.1 hf with hf | hS'
      · rcases mem_union.1 hf with hf | hD
        · rcases mem_union.1 hf with hT | hW
          · exact Or.inl (mem_singleton.1 hT)
          · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
            exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
          exact Or.inr (Or.inl ⟨l, Or.inr rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
        exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
      have he := mem_range.1 (mem_product.1 hp).1
      exact Or.inr (Or.inr (Or.inr ⟨e, by omega, a, b, rfl⟩))
  have hcs : ∀ c ∈ cs, w678170 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, w328377 f (mem_product.1 hp).2, rfl⟩
          · obtain ⟨⟨a, j⟩, -, rfl⟩ := mem_image.1 hc
            exact Or.inr (Or.inl ⟨a, j, rfl⟩)
        · obtain ⟨⟨e, j⟩, hp, rfl⟩ := mem_image.1 hc
          have he := mem_range.1 (mem_product.1 hp).1
          exact Or.inr (Or.inr ⟨e, by omega, Or.inl ⟨j, rfl⟩⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
        have he := mem_range.1 he
        exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inl rfl)⟩)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have he := mem_range.1 he
      exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inr rfl)⟩)
  have hconst : ∀ c ∈ cs, v208099 F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine w645148 (w101610 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ w484953 g H := w834687 hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := w230241 hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, v208099 F 𝓑.t y g H f → v208099 F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine w645148 hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast w839725
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.v185394 := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (w324565 hS)
  have w405487 : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = w817329 𝓑 e a b) → f ∈ fs := by
    rintro f (rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton_self _))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
    · exact mem_union_right _ (mem_image.2 ⟨(e, a, b), mem_product.2 ⟨mem_range.2 (by omega),
        mem_univ _⟩, rfl⟩)
  have hcs' : ∀ c, w678170 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, w405487 f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ w656304 ∪ w000157).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ w656304 ∪ w000157).card ≤ (fs ∪ w656304).card + w000157.card := card_union_le _ _
    have w915672 : (fs ∪ w656304).card ≤ fs.card + w656304.card := card_union_le _ _
    have w905775 : fs.card ≤ (w271615 ∪ w037979 ∪ w815384 ∪ w207340).card + w941695.card := card_union_le _ _
    have w383179 : (w271615 ∪ w037979 ∪ w815384 ∪ w207340).card ≤ (w271615 ∪ w037979 ∪ w815384).card + w207340.card := card_union_le _ _
    have w550517 : (w271615 ∪ w037979 ∪ w815384).card ≤ (w271615 ∪ w037979).card + w815384.card := card_union_le _ _
    have w548892 : (w271615 ∪ w037979).card ≤ w271615.card + w037979.card := card_union_le _ _
    have w421463 : w271615.card = 1 := card_singleton _
    have w858088 : w037979.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have w564439 : w815384.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have w670335 : w207340.card ≤ n := card_image_le.trans (by simp [w910356])
    have w903376 : w941695.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have w227430 : w656304.card ≤ n := card_image_le.trans (by simp [w910356])
    have w948014 : w000157.card ≤ n := card_image_le.trans (by simp [w910356])
    have w641153 : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have w349820 : cs.card ≤ (w479701 ∪ w386335 ∪ diffs ∪ prods).card + w985579.card := card_union_le _ _
    have w339976 : (w479701 ∪ w386335 ∪ diffs ∪ prods).card ≤ (w479701 ∪ w386335 ∪ diffs).card + prods.card :=
      card_union_le _ _
    have w028972 : (w479701 ∪ w386335 ∪ diffs).card ≤ (w479701 ∪ w386335).card + diffs.card := card_union_le _ _
    have w362454 : (w479701 ∪ w386335).card ≤ w479701.card + w386335.card := card_union_le _ _
    have w838923 : w479701.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, w910356])
    have w681793 : w386335.card ≤ n * n := card_image_le.trans (by simp [w910356])
    have w976900 : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, w910356])
    have w480103 : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have w143962 : w985579.card ≤ n + 1 := card_image_le.trans (by simp)
    have w589096 : w479701.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      w838923.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := w926912 hn hm hg1
      _ ≤ G g := w048693
  ·
    intro f hf
    have w691974 : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : v208099 F 𝓑.t y (G g) (G g * (1 + H)) f from
      w645148 h w691974 (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) w385406
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact w645148 (w947328 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact w913368 hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have w256002 : g = 1 := by omega
              subst w256002
              exact w698813 hG hS         he a b
            · exact w897191 hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact w385533 hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact w584760 hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have w980044 : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨w980044 _ (w405487 _ (Or.inl rfl)),
      fun l => ⟨w980044 _ (w405487 _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      w980044 _ (w405487 _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => w980044 _ (w405487 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => w980044 _ (w405487 _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end w387988.w897473
