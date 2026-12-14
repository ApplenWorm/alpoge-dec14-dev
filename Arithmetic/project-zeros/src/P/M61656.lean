module
public import P.M91349
public import P.M54249
public import P.M70864
public import P.M01722
public import P.M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w567058

section Laws

variable {w : w883580.w178017}

theorem w377017 {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k} (hX : w380137 w975236)
    {x x' : κ → w.A.M.F} (hx : ∀ k, v050344 (w975236 k) (x k) ∧ (x k).v463997 = 0)
    (hx' : ∀ k, v050344 (w975236 k) (x' k) ∧ (x' k).v463997 = 0) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := w890687 (W := w.A.tow058570) (Z' := fun _ : w131897 => ()) hX
    (v724198.w873154 (Loc.v361912 hX.1)) (fun k => w471628 w.A (w975236 k))
    (fun k y hy => ⟨w518011 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (v887503.w918122 (X := w.A.M.F) _)
    (v887503.w918122 (X := w.A.M.F) _)
  have h2 : dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := w381257 Finset.univ x) (y := w381257 Finset.univ x')
  nlinarith [sq_nonneg (dist (w381257 Finset.univ x) (w381257 Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ w776805)] (e : w561867 Pl w776805 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem w014819 (B' : w131897 → Box Q) (Z : w131897 → Box N) (w182151 : w369767 (v908891 B' Z)) (d : Pl ⊕ w776805 → w.A.M.F)
    (hd : ∀ x, v050344 (fun o => split e Q (w961946 (B' o) (Z o)) x) (d x) ∧ (d x).v463997 = 0) :
    w530770 (w381257 Finset.univ d) (w851296 w.A.tow058570 B') =
      ∑ x, w530770 (d x) (w851296 w.A.tow058570 fun o => split e Q (B' o) x) := by
  set w847231 : ∀ x : Pl ⊕ w776805, w131897 → v932501 e Q x × v932501 e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with w133151
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((w064388 e Q).prodMap (w064388 e N))
  have w527015 : w369767 fun o x => w847231 x o :=
    v477383.w723595 (v477383.w546029 (Equiv.ofBijective _ hΦ)) _ w182151
  obtain ⟨-, w694585⟩ := w834876.mp w527015
  obtain ⟨w213914, -, -⟩ := w250976.mp w182151
  have hsB : w369767 fun o => split e Q (B' o) := w263571 e Q w213914
  obtain ⟨w452937, w252495⟩ := w834876 (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have w662658 : w851296 w.A.tow058570 B' = w851296 w.A.tow058570 (fun o => split e Q (B' o)) := by
    have w990265 : w704569 (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := w705701 (W := w.A.tow058570) w213914.1 w990265
    rw [w369767.H w213914, w369767.H hsB, Fintype.card_of_bijective (w064388 e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have w736253 : w851296 w.A.tow058570 (fun o => split e Q (B' o)) =
      w381257 Finset.univ fun x => w851296 w.A.tow058570 fun o => split e Q (B' o) x :=
    (w883580.w950493 w.A w252495 (fun x => (w452937 x).1)).symm
  rw [w662658, w736253]
  apply w920300.w648824.w662499.w448256 w694585
  · intro x
    refine ⟨w920300.w648824.w662499.w858294 ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [w133151, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [w961946]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [w961946]
      rw [h1, h2]
  · intro x
    refine ⟨w920300.w648824.w662499.w858294 ?_ (w866599 (w452937 x).1), v477383.w521421 _ (w452937 x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem w451069 (B : w131897 → Box Q) (hB : w369767 B) :
    w225675 (w851296 w.A.tow058570 B) = √(∑ α, Real.log (Q α)) := by
  have h1 := w761826 (W := w.A.tow058570) hB.1
  rw [w369767.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (w603083 _)]

end Laws

section w626514

theorem w149812 {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (w743664 : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (w517172 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have w143865 : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add w143865
  have w299194 : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT w743664
  have w396298 : (n : ℝ) ≤ G := le_trans w517172 w743664
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w736210 : 0 ≤ G := by linarith
  have w846707 : 0 ≤ t := by linarith
  have w688451 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w129781 : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right w396298 (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have w911673 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [w911673]; nlinarith [sq_nonneg G]
        nlinarith
      have w376869 : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra w428842
  have hcon := not_le.mp w428842
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem w595755 {T t o w824006 : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (w939206 : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (w463283 : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (w484146 : 0 ≤ w824006) (w632604 : w824006 ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + w824006 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * w824006 / t := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w846707 : 0 < t := by linarith
  have w909232 : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have w729626 : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have w833172 : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have w775561 : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have w802658 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have w425443 : w824006 ≤ T := by
    have h1 : w824006 ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ w484146 w404670.le (by norm_num)).mp h1
  have hsplit : w824006 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      w824006 * o * (6 * p + 4 * i) + w824006 / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : w824006 / t * (26 * p + 44 * i) ≤ 60 * M * w824006 / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right w846707, w775561]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have w236722 : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ w857782 hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans w833172 w909232) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : w824006 * o * (6 * p + 4 * i) ≤ u / 100 := by
    have w911673 : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [w775561]; linarith
    have h1 : w824006 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have w687105 : o ≤ 2 * (u / T ^ 10) := le_trans w939206 (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc w824006 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul w425443 w687105 ho w404670.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end w626514

end w920300.w450190
