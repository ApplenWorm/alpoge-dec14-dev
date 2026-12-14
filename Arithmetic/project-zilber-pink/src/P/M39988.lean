import P.M89277
import P.M10278
import P.M68563
import P.M20686
import P.M20590
import P.M21238
import P.M53159
import P.M19053
set_option autoImplicit false
noncomputable section
section
namespace w228282.v527414
open Matrix w228282.w642562.w641763
theorem w224680 (hC : w228282.w561806) : w928044 := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 10) k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 10 hd₀)
    refine w299695.up (w299695.v791119 (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => w084906 (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => w084906 (m := m) (n := n) N).card := Finset.card_image_le
        _ = (w084906 (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact w316197 N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (w084906 (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have w255646 : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨w701057.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, w521748⟩ := exists_linearIndependent ℚ (Set.range v)
      have w213324 : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := w213324.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card w521748).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) w521748).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have w445413 : ∀ A, lift A ∈ w084906 (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact w701057.2 (by simp)
      have w973118 : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have w787920 : ∀ k, f k ∈ w084906 (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact w445413 _
        · exact w701057.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [w973118 _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have w138681 : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 w138681
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact w973118 _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 w787920, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [w255646, ← hbs]; exact Submodule.subset_span hb
      · rw [w255646, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ w084906 (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨w441061, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (w701057.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let w491099 : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * w491099 k = 0 := by
      intro i
      have h := w525776 f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, w491099]
      rw [← h]; exact hfU _ i.2.2
    have w477261 := w441061 w491099 hyk
    by_contra hno
    push_neg at hno
    have w307406 : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, w579332, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have w259668 : w810138.w527224.w488775 (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have w651042 : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, v780494 l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := w579332 ⟨B, w701057.2 hB, hyU⟩
            simp only [A] at h0
            have : v780494 l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [v780494, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [v780494]
          | add y₁ y₂ _ _ h₁ h₂ => rw [w740019, h₁, h₂, add_zero]
          | smul c y _ h => rw [w339465, h, mul_zero]
        have hpx : v780494 l x = 0 := by
          by_contra w713276
          obtain ⟨y, hy, hy'⟩ := hno l w259668 w713276
          exact hy' (w651042 y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = v780494 l x := by simp [v780494, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := w307406 w491099 w477261
    have hfx : f x = ∑ k, w491099 k * x k.1 k.2 := by
      rw [w525776 f x, Fintype.sum_prod_type]; simp only [w491099]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end w228282.v527414
end
section
namespace w228282.v527414
open Matrix w228282 w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w373844 (h1 : w228282.w819929) (h2 : w228282.w867821) : w228282.w642562.w641763.w420713 := by
  intro g r R₀ hF₀
  have w527559 := (h1 g r).1 ℚ
  have w062960 := (h1 g r).2.2.2
  obtain ⟨-, w490391, w025558⟩ := (h2 g r).1 ℚ
  have w951127 : v602622 (0 : ℚ) (0 : v460876 g ℚ) (0 : w772616 g r ℚ) 0 = 0 := by
    have := (w527559 0 0 1 0 0 0 0 0 0).1; simpa using this
  have w651891 : ∀ (t c : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ), t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (w527559 0 c t 0 a 0 v 0 S).1; rw [w951127, zero_add] at this; simpa using this
  have w659188 : ∀ (c c' : ℚ) (a a' : v460876 g ℚ) (v v' : w772616 g r ℚ) (S S' : w599178 r ℚ), v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (w527559 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hF₀.s)
    refine w299695.up (w299695.v791119 (k := 0) hF₀.w641148 ?_)
    rw [hC]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 w139207 L 𝔮 hG
    obtain ⟨w190203, w419551, -, w846249, w209012, w075152, w303194, w707706, w536209, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have w595136 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have w221389 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have w597482 : 0 ≤ Y := by positivity
    have w722820 : 1 ≤ Y := by nlinarith
    have w594193 : 2 ≤ Y := by nlinarith
    have w381300 : (N : ℤ) ≤ Y := by nlinarith
    have w715305 : (q : ℤ) ≤ N := by exact_mod_cast w419551
    have w363424 : (0 : ℤ) < q := by exact_mod_cast w190203
    have w287166 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have w101366 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (w613553 g) : ℤ) ≤ Y := by
      simp only [w613553, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have w513829 : w764634 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact w997548
    have w527437 : w764634 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (w846249 i j).trans w381300
    have w459579 : w764634 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (w209012 i j).trans w381300
    have w071167 : (q : ℚ) ≠ 0 := by exact_mod_cast w190203.ne'
    set b : w772616 g r ℚ := w228282.w642562.w641763.w733864 q V₀ with hb
    set c : w599178 r ℚ := w228282.w642562.w641763.w733864 q S₀ with hc
    have w245832 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, w228282.w642562.w641763.w733864, smul_smul, mul_inv_cancel₀ w071167, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, w228282.w642562.w641763.w733864, smul_smul, mul_inv_cancel₀ w071167, one_smul]
    obtain ⟨-, w728137, hconj⟩ := w025558 1 (one_mem _) b c
    have w229893 : v453658 1 b c * v453658 1 (-b) (-c) = 1 := by
      rw [w728137]; simp [w601501, w490391]
    have w826528 : v453658 1 (-b) (-c) * v453658 1 b c = 1 := by
      obtain ⟨-, w689457, -⟩ := w025558 1 (one_mem _) (-b) (-c)
      rw [w689457]; simp [w601501, w490391]
    have hinv : (v453658 1 b c)⁻¹ = v453658 1 (-b) (-c) := Matrix.inv_eq_right_inv w229893
    have hφ : ∀ (t : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ), w238469 a → v453658 1 b c * v602622 t a v S * (v453658 1 b c)⁻¹ =
        v602622 t a (v - a * b + t • b) (S + w601501 b v - (2 : ℚ)⁻¹ • w601501 b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, w229893, Matrix.mul_one]
      simp
    have w883271 := (w062960 true 𝔥 w139207 L w075152).1
    have w775482 : ∀ (t : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ), a ∈ 𝔥 → v ∈ w139207 → S ∈ L →
        v453658 1 b c * v602622 t a v S * (v453658 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha w573381 hS
      exact (w303194 _).1 ((w883271 _).2 ⟨t, by simp, a, ha, v, w573381, S, hS, rfl⟩)
    have w700477 : ∀ {k : ℕ} (M : v460876 (g + r) ℤ), k ≤ 8 → w764634 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (w421643 g r N hk)
    have w007364 : ∀ P Q : v460876 (g + r) ℚ, v453658 1 b c * (P + Q) * (v453658 1 b c)⁻¹ =
        v453658 1 b c * P * (v453658 1 b c)⁻¹ + v453658 1 b c * Q * (v453658 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : v460876 (g + r) ℚ), v453658 1 b c * (t • P) * (v453658 1 b c)⁻¹ =
        t • (v453658 1 b c * P * (v453658 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have w374110 : v453658 1 b c * (0 : v460876 (g + r) ℚ) * (v453658 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have w493827 : v453658 1 b c * (v453658 1 (-b) (-c) * A * v453658 1 b c) * (v453658 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [w229893, Matrix.one_mul, Matrix.mul_assoc, w229893, Matrix.mul_one]
    have w982313 : v453658 1 (-b) (-c) * A * v453658 1 b c ∈ mk true 𝔥 w139207 L := (w303194 _).2 (by rw [w493827]; exact hA)
    obtain ⟨t, -, a, ha, v, w573381, S, hS, hXe⟩ := (w883271 _).1 w982313
    have w554030 : v602622 t a v S = t • v602622 1 0 0 0 + v602622 0 a 0 0 + v602622 0 0 v 0 + v602622 0 0 0 S := by
      rw [w651891, w659188, w659188, w659188]; simp
    rw [← w493827, hXe, w554030, w007364, w007364, w007364, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine w100812 (q : ℚ) w071167 (w775482 1 0 0 0 𝔥.zero_mem w139207.zero_mem L.zero_mem) (w688145 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have w109726 : w764634 (Y ^ 2) ((2 : ℤ) • S₀) := w532476 w597482 2 (by rw [pow_one]; norm_num; linarith) w459579
        refine w700477 _ (show 3 ≤ 8 by norm_num) (w118407 w597482 w101366 ?_ (w243332 (pow_nonneg w597482 2)) (w063709 w722820 w527437 (by norm_num)) w109726)
        rw [abs_of_pos w363424]; nlinarith
      · rw [w380844, hφ 1 0 0 0 w672092, w651891, w245832, w848856, hSc]
        congr 1 <;> simp [w601501] <;> module
    ·
      refine w074627 _ (fun a => v453658 1 b c * v602622 0 a 0 0 * (v453658 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (w707706 ha)
      · beta_reduce; rw [w951127]; exact w374110
      · intro x y; beta_reduce; rw [← w007364, w659188]; simp
      · intro s x; beta_reduce; rw [← conj_smul, w651891]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have w852559 : w764634 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans w381300
      refine w100812 (2 * (q : ℚ) ^ 2) (by positivity) (w775482 0 _ 0 0 ha₀ w139207.zero_mem L.zero_mem)
        (w688145 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-w458899 V₀ (A₀ * V₀))) ?_ ?_
      · have w030833 : w764634 (Y ^ 3) (A₀ * V₀) := w863284 w597482 hcard w852559 w527437
        have w860464 : w764634 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := w063709 w722820 (w532476 w597482 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) w852559 : w764634 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : w764634 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := w216306 (w063709 w722820 (w532476 w597482 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) w030833 : w764634 (Y ^ (1 + 3)) _) (by norm_num))
        have w989030 : w764634 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          w863284 w597482 hcard (w863284 w597482 hcard (w491728 w030833) w513829) w527437
        have w151782 : w764634 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          w863284 w597482 hcard (w863284 w597482 hcard (w491728 w527437) w513829) w030833
        have w977972 : w764634 (Y ^ 7) (-w458899 V₀ (A₀ * V₀)) := w216306 (w281003 w594193 w989030 w151782)
        exact w700477 _ (show 8 ≤ 8 by norm_num) (w118407 w597482 w101366 (by simp; positivity) w860464 h2' w977972)
      · rw [w380844, hφ 0 _ 0 0 (w075152.1 _ ha₀), w651891, w848856, w227485, w848856, w711798, w227485,
          w241636, w711798, w245832]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [w272130, w580215]; push_cast; module
    ·
      refine w074627 _ (fun v => v453658 1 b c * v602622 0 0 v 0 * (v453658 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (w536209 w573381)
      · beta_reduce; rw [w951127]; exact w374110
      · intro x y; beta_reduce; rw [← w007364, w659188]; simp
      · intro s x; beta_reduce; rw [← conj_smul, w651891]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have w389445 : w764634 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans w381300
      refine w100812 (q : ℚ) w071167 (w775482 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (w688145 0 0 ((q : ℤ) • V₁) (w458899 V₀ V₁)) ?_ ?_
      · have w860464 : w764634 (Y ^ 5) ((q : ℤ) • V₁) := w063709 w722820 (w532476 w597482 _ (by
          rw [pow_one, abs_of_pos w363424]; linarith) w389445 : w764634 (Y ^ (1 + 1)) _) (by norm_num)
        have w989030 : w764634 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := w863284 w597482 hcard (w863284 w597482 hcard (w491728 w389445) w513829) w527437
        have w151782 : w764634 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := w863284 w597482 hcard (w863284 w597482 hcard (w491728 w527437) w513829) w389445
        exact w700477 _ (show 6 ≤ 8 by norm_num) (w118407 w597482 w101366 (by simp; positivity) (w243332 (pow_nonneg w597482 5)) w860464
          (w281003 w594193 w989030 w151782))
      · rw [w380844, hφ 0 0 _ 0 w672092, w651891, w848856, w241636, w245832]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), w272130]; simp [w601501]
    ·
      refine w074627 _ (fun S => v453658 1 b c * v602622 0 0 0 S * (v453658 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [w951127]; exact w374110
      · intro x y; beta_reduce; rw [← w007364, w659188]; simp
      · intro s x; beta_reduce; rw [← conj_smul, w651891]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have w886499 : w764634 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans w381300
      refine w100812 1 one_ne_zero (w775482 0 0 0 _ 𝔥.zero_mem w139207.zero_mem hS₁) (w688145 0 0 0 S₂) ?_ ?_
      · exact w700477 _ (show 2 ≤ 8 by norm_num) (w118407 w597482 w101366 (by rw [abs_zero]; exact pow_nonneg w597482 _) (w243332 (pow_nonneg w597482 1))
          (w243332 (pow_nonneg w597482 1)) w886499)
      · rw [w380844, hφ 0 0 0 _ w672092, one_smul]; simp [w601501]
  ·
    intro N γ 𝔮 w271382 hγ w183926 w303194 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have w595136 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have w221389 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have w597482 : 0 ≤ Y := by positivity
    have w381300 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (w613553 (g + r)) : ℤ) ≤ Y := by
      simp only [w613553, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have w776423 : w764634 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans w381300
    have w814186 : w764634 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := w183926 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans w381300
    have w512847 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have w284352 : v886128 γ⁻¹.1 * v886128 γ.1 = 1 := by
      rw [show v886128 γ⁻¹.1 * v886128 γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (w711798 _ _).symm, w512847]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have w130818 : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := by
      rw [show v886128 γ.1 * v886128 γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (w711798 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (v886128 γ.1)⁻¹ = v886128 γ⁻¹.1 := Matrix.inv_eq_left_inv w284352
    intro A hA
    have hA' : v886128 γ.1 * A * (v886128 γ.1)⁻¹ ∈ w271382.toSubmodule := (w303194 A).1 hA
    have w266882 : v886128 γ⁻¹.1 * (v886128 γ.1 * A * (v886128 γ.1)⁻¹) * v886128 γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [w284352, Matrix.one_mul, Matrix.mul_assoc, w284352, Matrix.mul_one]
    rw [← w266882]
    refine w074627 _ (fun X => v886128 γ⁻¹.1 * X * v886128 γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have w166854 : w764634 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans w381300
      refine w100812 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (w303194 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [w130818, Matrix.one_mul, Matrix.mul_assoc, w130818, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := w863284 w597482 hcard (w863284 w597482 hcard w814186 w166854) w776423 i j
        exact hb.trans (w421643 g r N (by norm_num))
      · rw [one_smul, w711798, w711798]; rfl
end w228282.v527414
end
section
namespace w228282.w642562
open Matrix w810138
open w810138.w527224 (w488775)
open w228282.w642562.w641763 (v644959 w786714 w719271)
open w228282.w642562.G (w292559 w756336 w983115 w230034 w838420 w337954 w796599)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w033155 (l1 : v804937) (e1 : w230523.w184138) : w641763.w312246 := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (w613553 g × Fin r) R₀ hF₀.w641148 (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) k₁)
    refine w299695.up (w299695.v791119 (k := 1) hF₀.w641148 ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun 𝔥 B τ X hX w707706 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ w707706.1
  have w732858 : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [w983621, J_squared, w739457, one_kronecker_one]
  have w842049 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (w846298 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have w484229 : ∀ (A : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℝ) x y,
      w230523.v407895 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [w230523.v407895, w842049, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have w087246 : (w040329 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = w814766 τ ⊗ₖ 1 := by
    rw [w937662, w983621, eq_neg_of_add_eq_zero_left a2]; rfl
  have w105579 := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ w398963 𝔥, ∀ y ∈ w821985 ℝ B, Y * y ∈ w821985 ℝ B := fun Y hY y hy =>
    w810138.w954241.w590988 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : v460876 g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact w983115 ⟨⟨(w292559 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (w838420 (K := ℝ) A b).subst (motive := (· ∈ w821985 ℝ B)) (w756336 (hB A hA b hb))) y hy)
  have w987625 : ∀ Y ∈ w398963 𝔥, ∀ x ∈ (w821985 ℝ B).comap (w415405 g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (w821985 ℝ B).comap (w415405 g r ℝ).toLinearMap := fun Y hY x hx => by
    show w415405 g r ℝ _ ∈ w821985 ℝ B
    rw [w079584]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, w042049, -, w682313⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (w040329 τ ⊗ₖ 1) ((w821985 ℝ B).comap (w415405 g r ℝ).toLinearMap) X
    ⟨by rw [w937662, J_transpose, w739457], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, w732858, neg_neg]),
      by rw [w983621, a1, w739457, one_kronecker_one], fun x y => by
        rw [w484229, w484229, w087246, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 w105579.1).eq, dotProduct_comm],
      fun x hx => by rw [w230523.w142498, w484229, w087246]; simpa using w105579.dotProduct_mulVec_pos hx⟩
    ⟨w732858 ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => w983115 (w415405 g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := w047994.w004446 fun p : w613553 g × Fin r => b p.1 p.2
      have e : w230523.w011396 z = (F : ℝ) • (w415405 g r ℝ).symm (w292559 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (w756336 (K := ℝ) hb)) _ hx) (w987625 _ w707706.2.2)
  have cast : ∀ x : w228282.w772616 g r ℚ, w292559 ℝ (v644959 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      w415405 g r ℝ (w230523.w343542 P *ᵥ (w415405 g r ℝ).symm (w292559 ℝ x)) := fun x => by
    rw [show x = w415405 g r ℚ ((w415405 g r ℚ).symm x) from rfl, w204920]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => w230034 (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => w337954 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (w756336 (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (w682313 _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (w230523.w343542 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * w230523.w343542 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← w484229, w042049, w230523.v407895, w842049, mulVec_mulVec, dotProduct_comm]
  have s2 : (w292559 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * w292559 ℝ A ⊗ₖ 1) := by
    have := congrArg (w292559 ℝ) (eq_neg_of_add_eq_zero_left (w707706.2.1 A hA))
    rw [← neg_mul, w838420, w838420, ← J_transpose, w292559, w292559, w292559, transpose_map, transpose_map] at this
    rw [w937662, w983621, w983621, ← w739457, ← neg_mul, ← J_transpose, ← w796599 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have w624511 : w230523.w343542 P * (w292559 ℝ A ⊗ₖ 1 * w230523.w343542 P) = w292559 ℝ A ⊗ₖ 1 * w230523.w343542 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (w987625 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have w886459 := congrArg transpose w624511
  have w407511 := w732858 ℝ
  simp only [transpose_mul] at w886459
  have w215507 : w292559 ℝ A ⊗ₖ 1 * w230523.w343542 P = w230523.w343542 P * w292559 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize w292559 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize w230523.w343542 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(w886459 * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [w624511] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + w407511 * (a * p) - w407511 * (p * a)
  refine w337954 (K := ℝ) ?_
  rw [w838420, w838420]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := w613553 g), Matrix.one_apply, w230523.w343542, -Fintype.sum_sum_type] using
    congrFun (congrFun w215507 (p, j)) (q, k)
end w228282.w642562
end
section
namespace w228282.w642562
open w810138 w810138.w527224
theorem w986616 (pos : w184742) (gram : w032418) : w941161 := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 hd₀)
    refine w299695.up (w299695.v791119 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (w611250 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, w630743, w367541⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have w073250 : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, w729349 (y ε) ∈ Submodule.span ℚ (w729349 '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine w630743 fun δ => w073250 _ _ ?_
  have h4 := w043654 ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : w729349 z = (l : ℚ)⁻¹ • (w729349 (y (γ * w i)) - (t : ℚ) • w729349 (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [w729349, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := w043654 φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact w367541 _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (w073250 _ _ a3))
end w228282.w642562
end
