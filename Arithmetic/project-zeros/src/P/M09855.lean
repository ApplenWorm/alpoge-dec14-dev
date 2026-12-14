module

public import P.M74305
public import P.M63204
public import P.M00916
public import P.M88786
public import P.M14576
public import P.M50030

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803.w456179

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795 w920300.w502244.w894803

section w697062

variable {w : w883580.w178017} {sc : w816080}

theorem w179712 (hT : w648824.w841544 sc) {M : ℕ} [NeZero M] (w463283 : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc M b) : v974137 J.tow223076.tow889322 sc.T 8 (w648824.v670591 sc 1) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w902941 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w414016 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := w648824.w992261 (σ := Unit) hT (by simpa using w902941) (Q := fun _ => M) (fun _ => w463283)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using w463283.trans w414016)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : w131897 → ZMod M, w369767 Z → w369767 (f ∘ Z) := fun Z w512847 => w512847.comp (v477383.w546029 f)
  have w713911 : v780494 (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 w713911
  have hY : ∀ Z : w131897 → ZMod M,
      (w889322.v361912 fun _ : Unit => J.tow223076.tow889322).Y (f ∘ Z) = J.tow223076.tow889322.Y Z := by
    intro Z
    show w381257 Finset.univ (fun α : Unit => J.tow223076.tow889322.Y fun o => (f ∘ Z) o α) = _
    rw [w352282.w191323 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem w233596 {Γ : Type} [Fintype Γ] (S : ℝ) : v974137 (v665726 : w889322 w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [v665726]

theorem w249859 {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (w889322 w Γ)) (h : ∀ y ∈ l, v974137 y S Λ e) :
    v974137 (l.foldr add v665726) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using w233596 (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := w755996 (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem w003186 {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → w889322 w Γ)
    (h : ∀ i, v974137 (F i) S Λ e) : v974137 (w974497 F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := w249859 (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [w974497, Finset.length_toList] using this

end w697062

theorem w440083 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype w776805] {e : w561867 Pl w776805 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q)
    (w158765 : a ≤ 2) (hT : w648824.w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w262979 : ∀ α, Real.log (e.w342685 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α))
    (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) {y : w889322 w (Box (e.w342685 a q))} {δ : ℝ}
    (h : Le (fun b c => w137891 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.w922134 a wi c π))
        ((Equiv.ofBijective _ (w470912 e w468052 wi)).symm (w961946 (e.ex a wi b) (e.ex a wi c))))
      (w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)) y δ) :
    Le (fun b c => w137891 e 1 (w168088 e a b c) (w961946 b c))
      (w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)) y
      (δ + w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, w650553, w885306, w895458, w138878⟩ := w379187 sc hT
  have w094685 : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card w776805 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : v974137 (w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card w776805 * 8)
      (Fintype.card Pl * (w648824.v670591 sc 1 + w648824.v670591 sc 1) + Fintype.card w776805 * w648824.v670591 sc 1) :=
    w755996 (w003186 _ fun π => w755996 (w892367 _ (w179712 hT (w262979 _) (J' (e.up π))))
        (w892367 _ (w179712 hT (w869645 _) (w757713 π))))
      (w003186 _ fun i => w892367 _ (w179712 hT (w262979 _) (J' (e (Sum.inr i)))))
  have w763468 : ∀ (b : Box (e.w342685 a Q)) (c : Box (e.w342685 a q)), (∀ π, e.w146183 a b π + e.w146183 a c π < Q (e.lo π)) →
      w137891 e 1 (w168088 e a b c) (w961946 b c) =
        w137891 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.w922134 a wi c π))
          ((Equiv.ofBijective _ (w470912 e w468052 wi)).symm (w961946 (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := w336001 e ha w468052 w094685 wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (w470912 e w468052 wi))).2 hs.symm, w451117]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.w922134 a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.w922134 a wi c π)) = 0 := by
      funext π; simp
    rw [h0, w370426]
  have w373821 : ∀ π, ((Finset.univ.filter fun b : Box (e.w342685 a Q) =>
      Q (e.lo π) < e.w146183 a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.w342685 a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := w468052.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.w342685 a Q (e.lo π) = M' := by rw [w130279 e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have w715728 : n' ≤ M' := by
      have := w094685 (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.w342685 a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.w342685 a Q) => Q (e.lo π) < e.w146183 a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.w342685 a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold w561867.w146183 at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have w423081 : ∀ v : ZMod (e.w342685 a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.w342685 a Q) => b (e.lo π) = v).card * e.w342685 a Q (e.lo π) =
          Fintype.card (Box (e.w342685 a Q)) := by
      intro v
      have := w370506 (Q := e.w342685 a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have w382820 : (Finset.univ.filter fun b : Box (e.w342685 a Q) => b (e.lo π) ∈ V).card * e.w342685 a Q (e.lo π) =
        V.card * Fintype.card (Box (e.w342685 a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.w342685 a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.w342685 a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.w342685 a Q))) (fun v w573381 => by
        rw [← w423081 v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact w573381, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.w342685 a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v w573381
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at w573381
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨w573381, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self w715728] using this
    have w787045 : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w957931 : (0 : ℝ) < sc.T ^ 10 := by rw [← w885306]; positivity
    have w328297 := hQ (e.lo π)
    rw [hn', hM'] at w328297
    push_cast at w328297
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have w517172 : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [w328297]) ha'
    calc ((Finset.univ.filter fun b : Box (e.w342685 a Q) => Q (e.lo π) < e.w146183 a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.w342685 a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.w342685 a Q)) / M' := by
          rw [eq_div_iff w787045.ne', ← hmM]; exact_mod_cast w382820
      _ ≤ n' * Fintype.card (Box (e.w342685 a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.w342685 a Q)) := by
          rw [div_le_iff₀ w787045]
          calc (n' : ℝ) * Fintype.card (Box (e.w342685 a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.w342685 a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ w957931.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.w342685 a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.w342685 a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card w776805) : (0 : ℝ) ≤ _)]
    linarith [hσ, w895458]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have w503071 : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← w885306, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine w879698 (w629013 (act' := fun b c => w137891 e 1 (w168088 e a b c) (w961946 b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => w841248 e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.w342685 a Q) =>
            Q (e.lo π) < e.w146183 a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.w342685 a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [w763468 p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := w505292 e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.w342685 a Q) =>
            Q (e.lo π) < e.w146183 a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.w342685 a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.w342685 a Q) => Q (e.lo π) < e.w146183 a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.w342685 a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ w423293 : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.w342685 a Q)) * Fintype.card (Box (e.w342685 a q)) := by
          gcongr with π
          exact w373821 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.w342685 a Q)) * Fintype.card (Box (e.w342685 a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.w342685 a Q)) * Fintype.card (Box (e.w342685 a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with w358442
    set z : ℝ := y⁻¹ with w080598
    have w333658 : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have w922698 : z ≤ 1 / 51 := by rw [w080598, one_div]; exact inv_anti₀ (by norm_num) w650553
    have w037412 : w648824.v670591 sc 1 = z ^ 3 := by
      unfold w648824.v670591
      rw [← w885306, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, w080598, inv_pow]
    have hκ : w001460 (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have w341115 : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul w333658,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have w650175 : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← w885306]
        have w742092 : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [w742092]
        exact pow_le_pow_of_le_one w333658 (by linarith) (by norm_num)
      unfold w001460
      rw [w341115]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [w650175, pow_nonneg w333658 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have w508645 : m ≤ y := hσ.trans w895458
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have w344415 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have w321628 : z ^ 33 ≤ z ^ 3 / 51 := by
      have w687945 : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one w333658 (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have w428159 : 8 * m * w001460 (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left w321628 hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have w917482 : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [w344415]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg w333658 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 w333658) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [w917482, h1, h2, h3]
    have w526117 : (Fintype.card Pl : ℝ) * (w648824.v670591 sc 1 + w648824.v670591 sc 1) + Fintype.card w776805 * w648824.v670591 sc 1 =
        m * z ^ 3 := by rw [w037412, hcard]; ring
    have w371495 : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card w776805 * 8) * w001460 (z ^ 88) sc.T =
        8 * m * w001460 (z ^ 88) sc.T := by rw [hcard]; ring
    have w441559 : w648824.v670591 sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [w138878]
    linarith [w526117, w371495, w428159, hfin, w441559]

end w920300.w502244.w894803.w456179
