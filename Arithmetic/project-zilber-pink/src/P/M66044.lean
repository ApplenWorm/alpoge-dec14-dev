import P.M56126
import P.M05444

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open w810138.w250134 MvPolynomial Height
open w299695 (w524132 w731930 Le)
open w228282.w642562 (w870640 ht w909225 w654877)
open w228282.w642562.w231710
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : w870640} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {w757149 : ValuationSubring ℂ → Prop} {t : ℝ}

theorem w440461 {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    w269440 z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [w269440, Pi.single_apply]

theorem v099498 (w814766 : H.w776904 (w731930 20)) (h : v568754 X Y (Sum.elim κ x)) (hW : w654877 k w757149 t) : w146287 (w978905 (w731930 4 X) κ x) x w757149
    (2 * ht (Sum.elim κ x) / Y + w731930 20 Y * (w909225 k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d w553964 s y y' ha hρ hd w253539 hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.w961102 .inl
  have w397505 := (h.w641148.w731930 4).mono h.le
  have one : 1 ≤ w731930 40 Y := le_trans (by norm_num) (w397505.w731930 40)
  have inj := w017588 c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : w978905 (w731930 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.v584265 v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.v584265 (w506208 (w829952 h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, w920107.2 (e.symm ▸ w829952 h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (v054026 z I' P s)
  have w430807 : ∀ j, Sum.elim (z ∘ I') z ∘ w802353 .inl (.inr j) = z ∘ w802353 I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, w971503, g⟩ := w228282.w642562.K.w672876 (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ w040741 (w731930 4 X) z := hz ▸ w920107.1 (hd i)
      refine (w936875 c1.sep (fun j => m1 _ (w100780 (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * v054026 z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact w253539 (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs w573381 => by
      subst hz
      obtain ⟨Q, w087246, w105579⟩ := hl v
      obtain ⟨I, w674330, w399631, w514551⟩ := w705800 ha v w553964 x d s w253539 hs w573381 (fun j hj e => (w087246 j hj e).1) w105579
      refine ⟨fun j => .inr (I j), fun j => w553964 (I j), w399631, fun j => w087246 _ (w674330 j), le_trans (le_of_eq ?_) w514551⟩
      refine (w031570 n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (w033010 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (w033010 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := w814766 _ _ (fun j => rename (w802353 .inl (.inr j)) (P j)) Y w397505 (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.v570375 cd) (.v570375 hc)) h.w641148) h.le)
    (fun j => w100780 ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, w430807, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (w802353 .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ w802353 I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← w440461, w195039, w430807]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (w195039 (V s) _ _ _).trans (by
        simp only [w430807, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, v054026]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (w077934 (w028654 c1.ind (w299695.w249048 (by norm_num) Y)) fun _ => rfl) A B A1 w971503
  have d0 := v778051 (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [w031570] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, w796040, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (w449148 z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact w449148 κ (w017588 c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (w909225 k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [w877789, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem w232604 {K X : ℕ} (h : w524132 X) : 4 * w731930 K X * w731930 16 X ≤ w731930 (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .v952775 (.v570375 (w299695.w249048 (Nat.le_add_right K 16) X)))
    (.v570375 (w299695.w249048 (Nat.le_add_left 16 K) X)) (h.w731930 _)).trans_eq ?_
  rw [w299695.w506559]; congr 1; omega
theorem w006725 {K X P c n : ℕ} (h : w524132 X) (h2 : X ≤ w731930 ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * w731930 K X * (w731930 20 (w731930 (4 + (K + 26)) X) + 2 + X) ≤ w731930 ((K + 99) * (2 ^ n + 1)) P := by
  have w747348 := (w299695.w249048 (show K ≤ 4 + (K + 26) by omega) X).trans (w299695.w765902 20 _)
  have w583709 := (w299695.w765902 K X).trans w747348
  refine (Le.add (j := 3) .v952775 (Le.mul (j := 2) (Le.mul (j := 1) .v952775 (.v570375 w747348)) (Le.add (j := 1)
    (Le.add (j := 0) (.v570375 le_rfl) .v952775) (.v570375 w583709))) ((h.w731930 _).w731930 20)).trans ?_
  rw [w299695.w506559, w299695.w506559]
  refine (w299695.w566885 _ h2).trans ?_
  rw [w299695.w506559, mul_add (K + 99), mul_one, add_comm]
  exact w299695.w249048 (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem w667671 {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (w042049 : 1 ≤ d) (w182631 : 0 ≤ c) (w682313 : 0 ≤ h) (w734003 : 0 ≤ z)
    (w450000 : 0 ≤ k) (x0 : 0 ≤ X) (w279962 : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ w279962 two_pos]
    linarith [mul_le_mul_of_nonneg_left a w450000, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg w182631 p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 w450000]

theorem w562050 (w814766 : H.w776904 (w731930 20)) (hW : w654877 k w757149 t) {w366876 : Type} [Fintype w366876] (e : w366876 → ν) {P n K : ℕ} (hP : w524132 P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (w716020 : n ≤ P) (inj : ∀ v ∈ w040741 P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → v568754 X Y (Sum.elim κ x) → w146287 (w978905 (w731930 4 X) κ x) x w757149 B →
      ht κ + (w909225 k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ w731930 K X * B) :
    ht (x ∘ e) ≤ w731930 ((K + 99) * (2 ^ n + 1)) P * (ht κ + (w909225 k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := v512875 (Sum.elim κ x) (K + 26) hP (m.trans w716020)
  obtain ⟨p1, p2, -⟩ := w708056 k hW
  have w042049 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v w573381 => inj v (w829952 (h1.trans (w299695.w765902 _ _)) w573381)
  rw [Sum.elim_comp_map, w796040 (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (w232604 (K := K) s.w641148)
  have w570428 := (Nat.cast_le (α := ℝ)).2 (w006725 s.w641148 h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 w570428
  exact (w667671 p1 p2 w042049 (w846707 κ) (w846707 _) (w846707 _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.w641148.w731930 _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.w641148.w731930 _).w731930 20))) n1 a (h X _ _ h1 s (v099498 w814766 s hW))).trans (mul_le_mul_of_nonneg_right w570428 (by linarith [w846707 κ]))

end w056784.w023567
