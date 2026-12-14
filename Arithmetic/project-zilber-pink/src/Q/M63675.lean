module
public import Q.M11462
public import Q.M15507

@[expose] public section

namespace w983227
variable [Val]
open Finset w552359
section
variable {k : ℕ}
lemma v027222 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (2 * 4 ^ a) → v188849 k, ∀ f : v188849 k → ℝ,
    ∑ v, ((∑ p, f (v + g p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2 := by
  obtain ⟨g, hg⟩ := w083519 a h
  obtain ⟨g', split⟩ : ∃ g' : Fin (2 * 4 ^ a) → v188849 k,
      ∀ F : v188849 k → ℝ, ∑ p, F (g' p) = 4 ^ a * F 0 + ∑ q, F (g q) :=
    ⟨fun p => (finProdFinEquiv.symm p).1.val • g (finProdFinEquiv.symm p).2,
      fun F => by
        rw [← finProdFinEquiv.sum_comp]; simp [Fintype.sum_prod_type, Fin.sum_univ_two]⟩
  refine ⟨g', fun f => ?_⟩
  have w579066 (ξ) : w049739 ℝ k ξ 0 = 1 := by rw [w772122, w849168]
  obtain ⟨c, hc0, hc⟩ := v715385 f
  have w106573 (b : v188849 k → ℝ) : ∑ v, (∑ ξ, b ξ * w049739 ℝ k ξ v) ^ 2 = 2 ^ k * ∑ ξ, b ξ ^ 2 := by
    simpa [sq, w579066] using conv b 0
  let r ξ := (4 ^ a + ∑ q, w049739 ℝ k ξ (g q)) / (2 * 4 ^ a) - if ξ = 0 then 1 else 0
  have w573381 (v) : (∑ p, f (v + g' p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k =
      ∑ ξ, c ξ * r ξ * w049739 ℝ k ξ v := by
    rw [← hc0, mul_div_cancel_right₀ _ (by positivity)]
    simp only [hc, w512891]
    rw [sum_comm]
    simp only [← mul_sum, split, w579066, r, mul_one, mul_sub, sub_mul, sum_sub_distrib, mul_ite,
      ite_mul, mul_zero, zero_mul, Fintype.sum_ite_eq', w849168, sum_div]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  have hr (ξ) : r ξ ^ 2 ≤ 9 / 16 := by
    by_cases h0 : ξ = 0
    · subst h0; norm_num [r, w849168, ← two_mul]
    have := hg ξ h0
    have : -(4:ℝ) ^ a ≤ ∑ q, w049739 ℝ k ξ (g q) := by
      simpa using sum_le_sum fun q (_ : q ∈ univ) =>
        show -1 ≤ w049739 ℝ k ξ (g q) by nlinarith [w754693 (K := ℝ) ξ (g q)]
    simp only [r, h0, if_false, sub_zero, div_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos (zero_lt_four (α := ℝ)) a]
  simp only [w573381]
  simp only [hc, w106573]
  rw [mul_left_comm, mul_sum _ _ (9 / 16 : ℝ)]
  gcongr with ξ
  rw [mul_pow]; nlinarith [hr ξ, sq_nonneg (c ξ)]
end
open w933934 Classical
open Fintype (card)

lemma w882565 {H : Type} [Fintype H] [AddCommGroup H] {D : ℕ} (hD : 0 < D) (g : Fin D → H)
    (hg : ∀ f : H → ℝ,
    ∑ v, ((∑ p, f (v - g p)) / D - (∑ u, f u) / card H) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (loc : J → H) (S : J → Prop),
      ∃ (pos : ℕ → J → H) (mv : ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
      (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C ∧
      ∀ v, card H * (#{j | S j ∧ pos m j = v} : ℝ) ^ 2 ≤
        (40 + card H * (45 / 64) ^ m) * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C := by
  have H0 : (0:ℝ) < card H := by exact_mod_cast Fintype.card_pos
  have w109557 : (0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S => ⟨fun _ => loc, fun _ _ => none, rfl, by simp, by simp,
      by simp; positivity, fun v => ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u => (#{j | S j ∧ loc j = u} : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5 / 4 * C + 10 * card H * (D + 1) ^ 2, fun J _ loc S => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = n u := ⟨_, fun _ => rfl⟩
    let dir : J → Option (Fin D) := fun j =>
      if S j then some ⟨v857391 (fun i => S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let w132496 := fun j => loc j + (dir j).elim 0 g
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ u, (n u : ℝ)) / card H := ⟨_, rfl⟩
    have w310890 : 0 ≤ μ := by rw [hμ]; positivity
    obtain ⟨pos, mv, a1, a2, a3, w560602, w531508⟩ := ih J w132496 fun j =>
      S j ∧ ⌈μ⌉₊ + D ≤ v857391 (fun i => S i ∧ w132496 i = w132496 j) j
    have out : ∀ u p, (#{j | loc j = u ∧ dir j = some p} : ℝ) ≤ n u / D + 1 := fun u p => by
      have k : ∀ j, loc j = u ∧ dir j = some p →
          (S j ∧ loc j = u) ∧ v857391 (fun i => S i ∧ loc i = u) j % D = p := by
        rintro j ⟨rfl, h⟩; simpa [dir, Fin.ext_iff] using h
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ dir j = some p})
        (t := range (n u / D + 1))
        (fun j => v857391 (fun i => S i ∧ loc i = u) j / D) (fun j hj => by
          have := w860225 (S := fun i => S i ∧ loc i = u) (k j (by simpa using hj)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hn u)))
        fun i hi j hj e => by
          have a := k i (by simpa using hi); have b := k j (by simpa using hj)
          exact w165958 (S := fun i => S i ∧ loc i = u) a.1 b.1
            (Nat.ext_div_mod e (a.2.trans b.2.symm))
      exact (Nat.cast_le.2 this).trans (by simpa using Nat.cast_div_le)
    have w995028 : ∀ v, (#{j | S j ∧ w132496 j = v} : ℝ) ≤ (∑ p, (n (v - g p) : ℝ)) / D + D := fun v => by
      refine le_trans ?_ ((sum_le_sum fun p (_ : p ∈ univ) => out (v - g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj => ?_) card_biUnion_le
      obtain ⟨h, rfl⟩ : S j ∧ w132496 j = v := by simpa using hj
      simp [w132496, dir, h]
    have w481695 : ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ v857391 (fun i => S i ∧ w132496 i = w132496 j) j) ∧
        w132496 j = v} : ℝ) ^ 2 ≤
        9 / 16 * ∑ v, (n v : ℝ) ^ 2 := by
      refine (sum_le_sum fun v _ => ?_).trans (hg _)
      have := card_le_card_of_injOn
        (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ v857391 (fun i => S i ∧ w132496 i = w132496 j) j) ∧
        w132496 j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ w132496 j = v}) (v857391 fun i => S i ∧ w132496 i = v)
        (fun j hj => by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2
            ⟨b, (w860225 (S := fun i => S i ∧ w132496 i = w132496 j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj => w165958 ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ v857391 (fun i => S i ∧ w132496 i = w132496 j) j) ∧
        w132496 j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · simpa using sq_nonneg _
      have : ((t + (⌈μ⌉₊ + D) : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (w995028 v)
      have := Nat.le_ceil μ
      rw [← hμ]; push_cast at *
      exact pow_le_pow_left₀ t.cast_nonneg (by linarith) 2
    have w495627 : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y + z + w →
        x ^ 2 ≤ 10 * y ^ 2 + 10 * z ^ 2 + 5 / 4 * w ^ 2 :=
      fun x y z w h h' => (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y - z), sq_nonneg (4 * (y + z) - w)])
    have w828684 : 0 ≤ ∑ v, (n v : ℝ) ^ 2 := by positivity
    simp only [hn]
    refine ⟨fun i => i.casesOn loc pos, fun i => i.casesOn dir mv, rfl, ?_, fun j hj =>
      (a3 j fun h => hj h.1).trans (by simp [w132496, dir, hj]), ?_, fun v => ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun p _ =>
        w495627 _ (n u / D) 1
        (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (add_le_add (out u p) le_rfl)) w109557.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ) * (10 * (D * ((∑ v, (n v : ℝ) ^ 2) / D ^ 2))) =
        10 * ∑ v, (n v : ℝ) ^ 2 by field_simp]
      have := w560602.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans w481695)
        (by norm_num)) _)
      nlinarith [mul_pos H0 w109557]
    · have := card_le_card_of_injOn
        (s := {j | S j ∧ w132496 j = v ∧ v857391 (fun i => S i ∧ w132496 i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (v857391 fun i => S i ∧ w132496 i = v)
        (fun j hj => mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj => w165958 ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k : #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤
          v857391 (fun i => S i ∧ w132496 i = w132496 j) j) ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj => ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        have := a3 j
        simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
        by_cases e : ⌈μ⌉₊ + D ≤ v857391 (fun i => S i ∧ w132496 i = w132496 j) j
        · exact .inr ⟨⟨hj.1, e⟩, hj.2⟩
        · obtain rfl : w132496 j = v := (this fun h => e h.2).symm.trans hj.2
          exact .inl ⟨hj.1, rfl, not_le.1 e⟩
      have w810668 : card H * μ ^ 2 ≤ ∑ v, (n v : ℝ) ^ 2 := by
        rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq
          (by rw [card_univ]; ring)
      have w475049 := mul_le_mul_of_nonneg_left (w495627 _ μ (D + 1) _ (Nat.cast_nonneg _)
        (((Nat.cast_le (α := ℝ)).2 k).trans (by
          rw [Nat.cast_add, Nat.cast_add]
          exact add_le_add_left (by linarith [Nat.ceil_lt_add_one w310890]) _))) H0.le
      have w303567 := (w531508 v).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans w481695)
        (by positivity)) _)
      replace w303567 := (le_of_eq (by congr!) : card H * (#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        v857391 (fun i => S i ∧ w132496 i = w132496 j) j) ∧ pos m j = v} : ℝ) ^ 2 ≤ _).trans w303567
      refine w475049.trans ?_
      rw [pow_succ _ m]
      nlinarith

theorem v132757 : w830890 := by
  intro a k hk
  obtain ⟨g, hg⟩ := v027222 a hk
  have hc : (card (v188849 k) : ℝ) = 2 ^ k := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 2 ^ k by positivity)
    (show (45 / 64 : ℝ) < 1 by norm_num)
  obtain ⟨C, hC⟩ := w882565 (D := 2 * 4 ^ a) (by positivity) g (fun f => by
    simp only [ZModModule.sub_eq_add, hc]; push_cast; convert hg f) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, -, h3, h4⟩ := hC J loc fun _ => True
  simp only [true_and, hc] at h3 h4
  push_cast at h3
  have hC' := Nat.le_ceil C
  have w819175 := (⌈C⌉₊).cast_nonneg (α := ℝ)
  rw [lt_div_iff₀ (by positivity)] at hm
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · have key : ∀ X Y : ℝ, 0 ≤ Y → 2 * 4 ^ a * X ≤ 40 * Y + C → 4 ^ a * X ≤ 1000 * Y + ⌈C⌉₊ :=
      fun X Y hY h => by linarith
    have := key _ _ (sum_nonneg fun _ _ => sq_nonneg _) h3
    rw [← Nat.cast_le (α := ℝ)]; push_cast
    convert this
  · have key : ∀ Y : ℝ, 0 ≤ Y → (40 + 2 ^ k * (45 / 64) ^ m) * Y + C ≤ 1000 * Y + ⌈C⌉₊ :=
      fun Y hY => by nlinarith [mul_le_mul_of_nonneg_right hm.le hY]
    have := (h4 v).trans (key _ (sum_nonneg fun _ _ => sq_nonneg _))
    rw [← Nat.cast_le (α := ℝ)]; push_cast
    convert this
end w983227
