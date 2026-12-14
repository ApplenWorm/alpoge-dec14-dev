import P.M67319
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.v747052
open Matrix Finset NormedSpace Filter Topology
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w739545 w748115 w213904)
open w926680 (w770535 w277309 w300119 w704127 w783655)
open w926680.A
variable {D : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z A B : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {g h : w427199 D.n ℝ} {x y : w295602 D.n ℝ}
open w926680 (w264673 w335350)
open w569026.w708367
variable {X : ℕ} {q : ℚ}

theorem w459611 {c : w427199 m ℚ} {N : ℕ} : w921278 N c ↔ ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ k • w093127 c ∈ w041377.range :=
  w773418.trans (exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => by
    choose f hf using fun i j => Subring.mem_bot.1 (h i j)
    exact ⟨of f, Matrix.ext fun i j => by simpa [w041377, w093127] using congrArg ((↑) : ℚ → ℝ) (hf i j)⟩,
  fun ⟨f, h⟩ i j => Subring.mem_bot.2 ⟨f i j, Rat.cast_injective (α := ℝ) (by simpa [w041377, w093127] using congrFun₂ h i j)⟩⟩)
theorem w280287 (A : w427199 m ℤ) : w093127 (w692049.w277309 A) = w041377 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w892976 {n : ℕ} (γ : w427199 n ℤ) (v : w295602 n ℤ) : w729349 (w684624 (γ *ᵥ v)) = w041377 γ *ᵥ w729349 (w684624 v) := funext fun i => by
  simp [w729349, w684624, w041377, mulVec, dotProduct]
theorem w529007 {n : ℕ} (α : w427199 n ℚ) (v : w295602 n ℚ) : w093127 α *ᵥ w729349 v = w729349 (α *ᵥ v) := funext fun i => by simp [w729349, w093127, mulVec, dotProduct]
variable (ρ a) in
def w892023 (d : ℕ) : Set (w427199 m ℝ) := {1, w093127 a} ∪ Set.range fun v : w295602 D.n ℤ => d • v647467 ρ (w729349 (w684624 v))
theorem w555748 {d k r : ℕ} (u : Lift ρ ψ a g A) (i : B * A = 1) (w456038 : k = 1 ∨ r = 1)
    (h : ∀ v, ∃ v', k • g *ᵥ w729349 (w684624 v) = w729349 (w684624 v) + r • w729349 (w684624 v')) {j : ℕ} : ∀ x ∈ Submodule.span ℤ (w892023 ρ a d) ^ j,
    ∃ y ∈ Submodule.span ℤ (w892023 ρ a d) ^ j, k ^ j • (A * x * B) = x + r • y := fun x => w857491 (w391106 i) k r (by
  have i' := mul_eq_one_comm.1 i
  have f : ∀ x ∈ w892023 ρ a d, A * x = x * A → ∃ y ∈ Submodule.span ℤ (w892023 ρ a d), k • (A * x * B) = x + r • y := fun x m c =>
    ⟨((k : ℤ) - 1) • x, Submodule.smul_mem _ _ (Submodule.subset_span m), by
      rw [c, mul_assoc, i', mul_one]
      rcases w456038 with rfl | rfl <;> module⟩
  rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
  exacts [f _ (.inl (.inl rfl)) (by simp), f _ (.inl (.inr rfl)) u.2.1, let ⟨v', e⟩ := h v
    ⟨_, Submodule.subset_span (.inr ⟨v', rfl⟩), show k • (A * (d • _) * B) = d • _ + r • d • _ by
      rw [mul_smul_comm, u.2.2, smul_mul_assoc, mul_assoc, i', mul_one, smul_comm, smul_comm r, ← smul_add, w698773, w698773, w698773,
        ← map_nsmul _ k, e, map_add, map_nsmul]⟩]) w456038

theorem w058865 (R : w765278 ρ ψ a z y t e X q) (hx : x ∈ D.X) (v) : -(v647467 ρ (L.w178655 D.L x *ᵥ v) * v647467 ρ v).trace ≤ X * w770535 D x v := by
  have k : ∀ v, |(v647467 ρ v ^ 2).trace| ≤ X * w770535 D x v := fun v => by
    obtain ⟨u, -, h, -⟩ := w224524 hx R.cut.2.1
    have l := w029953 R.pair.1 u
    obtain ⟨i, j, -⟩ := w890894 R.pair.1 l
    have := R.w033404.2.2 (exp (ad D.L ℝ u) *ᵥ v)
    rwa [h, show w770535 D _ _ = w770535 D x v from (w586945 (w239370 (w535715 u))).w770535 x v, ← mul_one (_ ^ 2), ← j, sq, ← mul_assoc, mul_assoc _ _ (exp _),
      ← l.2.2, ← mul_assoc, ← l.2.2, trace_mul_comm, ← mul_assoc, ← mul_assoc, i, one_mul, ← sq] at this
  have h := (L.w915505 hx).1
  have n : w770535 D x (L.w178655 D.L x *ᵥ v) = w770535 D x v := by
    simpa only [L.w805931] using Is.w770535 (a := D.y₀) (a' := D.y₀) (m := D.mem) (m' := D.mem) ⟨L.w310680 h, L.w582246 h⟩ x v
  have w456038 := (abs_le.1 (k (L.w178655 D.L x *ᵥ v + v))).1
  have w475049 := (abs_le.1 (k (L.w178655 D.L x *ᵥ v - v))).2
  generalize L.w178655 D.L x *ᵥ v = u at *
  simp only [w770535, w698773, map_add, map_sub, sq, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub, trace_mul_comm (w258383 ρ v) (w258383 ρ u),
    mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at n w456038 w475049 ⊢
  rw [n] at w456038 w475049
  linarith

theorem v844889 (w991054 : w264673) (w377640 : w335350) (n m : ℕ) : ∃ c : ℕ, ∀ (D : w063846) ρ ψ a z y t e X q, D.n ≤ n → w765278 (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ w093127 ψ * w961203 ρ z x = Pᵀ * P ∧ (∀ b ∈ w892023 ρ a d, b ∈ w041377.range) ∧ w689164 (N := N) {b | Commute b (w093127 a)}
      (Submodule.span ℤ (w892023 ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, w915672, h3⟩ := And.intro (w377640 n) (And.intro (w991054 n) (w395860 m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * w915672, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, w603763⟩ := R.pair
  have o : D.v463352 D 1 := (p.inv 0).2.1 ▸ w846888 (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, w456816, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (w459611.2 ⟨1, one_pos, le_rfl, 1, by simp [w364151]⟩)
    ⟨R.cut.2.1, by simp [w364151]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x w456816
  obtain ⟨P, P', i, w137746⟩ := w534913 (show (w093127 ψ * w961203 ρ z x).PosDef from w366948 p R.cut.2.1 w603763 hx)
  have i' := mul_eq_one_comm.1 i
  choose k w450000 w456038 w475049 using fun j => w459611.1 (R.den.1 j)
  have w468464 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • w093127 (ρ j) ∈ w041377.range := ⟨∏ j, k j, prod_pos fun j _ => w450000 j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (w456038 j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (w475049 j) _⟩
  have int : ∀ b ∈ w892023 ρ a d, b ∈ w041377.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := w459611.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [v647467, smul_sum, smul_comm d, w729349, w684624, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, w093127 a} ∪ Set.range fun j => d • v647467 ρ (w729349 (w684624 (U.1ᵀ j)))
  have s1 : s ⊆ w892023 ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (w093127 a)ᵀ * (Pᵀ * P) = Pᵀ * P * -w093127 a := by
    rw [← w137746, ← mul_assoc, w161975 p, neg_mul, mul_neg, mul_assoc, mul_assoc, (w175835 p (.refl _) (w220290 p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (w427199 m ℝ)) = {b | Commute b (w093127 a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (w220290 p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← w364151, ← w126567, ← one_mulVec (Pi.single j 1), ← map_one w041377, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, w698773, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (w258383 ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • v647467 ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (w130462 p w603763 R.w051283 u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (w391106 i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (w468464.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine w814977 i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [w093127, trace, mul_apply] using this) two_pos.le
      refine w814977 (y := -(d • v647467 ρ (L.w178655 D.L x *ᵥ w729349 (w684624 (U.1ᵀ j))))) i (by
        simp only [← w137746, transpose_smul, smul_mul_assoc, ← mul_assoc, w751745 p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, w309961 p hx, mul_assoc]) (by positivity) ?_
      have w747348 := (w058865 R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (w842308 hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w747348 d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact w487574 w468464 (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans w468464)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans w468464)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (w093127 a)ᵀ * bᵀ = bᵀ * (w093127 a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have w648140 : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (w007366 i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * w093127 a = w093127 a * y from w648140.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * w093127 a - aQ * y - (w093127 a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, w137746, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩

end w581521.w569026.v747052
