import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w239289

theorem w881442 {K : Type} [Field K] {n : ℕ} (m : Fin n → Fin n → K) (h : ∀ i j, i < j → m i j = 0) (hd : ∀ i, m i i ≠ 0)
    (c : Fin n → K) (i : Fin n) (hc : ∀ j, i < j → ∑ l, c l * m l j = 0) :
    (∀ j, i < j → c j = 0) ∧ ∑ l, c l * m l i = c i * m i i := by
  have one : ∀ j, (∀ l, j < l → c l = 0) → ∑ l, c l * m l j = c j * m j j := fun j hj =>
    Finset.sum_eq_single j (fun l _ hl => (lt_or_gt_of_ne hl).elim (fun e => by rw [h l j e, mul_zero])
      fun e => by rw [hj l e, zero_mul]) (by simp)
  have : ∀ j, i < j → c j = 0 := fun j => by
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      intro hj
      exact (mul_eq_zero.1 ((one j fun l hl => ih l hl (hj.trans hl)).symm.trans (hc j hj))).resolve_right (hd j)
  exact ⟨this, one i this⟩

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {n : ℕ}

theorem w794261 (a : Fin n → Ω) (f : Fin n → Fin n → Ω) :
    up K (∑ i, a i • f i) = ∑ i, algebraMap Ω K (a i) • up K (f i) := by
  refine Prod.ext (funext fun j => ?_) ?_ <;> simp [up, Prod.fst_sum, Prod.snd_sum, Algebra.smul_def]

theorem w103019 {ε : Matrix (Fin n) (Fin n) Ω} {e : Basis (Fin (n + 1)) K (w467740 K n)} (he : w916388 ε e) (g : w467740 K n) :
    e.repr g (.last n) = g.2 := by
  have := congrArg Prod.snd (e.sum_repr g)
  rw [Fin.sum_univ_castSucc] at this
  simpa [he.1, he.2, up, Prod.snd_sum] using this

theorem w820304 {ε m : Matrix (Fin n) (Fin n) Ω} {e : Basis (Fin (n + 1)) K (w467740 K n)} (he : w916388 ε e) (i j : Fin n) :
    e.repr (up K ((m * ε) i)) j.castSucc = algebraMap Ω K (m i j) := by
  have : (m * ε) i = ∑ l, m i l • ε l := funext fun j => by simp [Matrix.mul_apply]
  rw [this, w794261 (m i) ε]
  simp [← he.1, Finsupp.single_apply, -algebraMap_smul]

end w239289

open w239289 in
theorem w882224 : w645892 := by
  intro k w265582 w733344 L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G D w859874 w418122 h ε e m M he hm hM b V hV
  have := hK.closed
  obtain ⟨ex, g2, -, -⟩ := w733344 K V
  obtain ⟨u, θ, x, hu, hθ, hx, xV, p, hp, ⟨c, p₀, hp₀, hc⟩, w, hs⟩ := h.shape b V hV
  have ho := w200391 hV
  obtain ⟨h1, h2⟩ := hm b
  have u0 := (g2 _ _ hu).1
  have w010263 := (g2 _ _ hθ).1
  have x0 := (g2 _ _ hx).1
  have hd : ∀ i, m b i i ≠ 0 := fun i => by
    have := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h2.v548843)
    rw [Matrix.det_mul, Matrix.det_of_lowerTriangular (m b) fun i j e => h1 i j e] at this
    exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul this.ne_zero) i (Finset.mem_univ i)
  have hd' : ∀ i, algebraMap Ω K (m b i i) ≠ 0 := fun i => by simpa using hd i
  have w504903 : ∀ v, v ∈ Submodule.span Ω (Set.range (m b * ε)) := fun v => by
    rw [h2.v548843.span_eq_top_of_card_eq_finrank (by simp)]
    trivial
  have co : ∀ v, ν b v ≤ 1 → ∃ a : Fin (r + 1) → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ v = ∑ i, a i • (m b * ε) i := fun v w573381 => by
    obtain ⟨a, rfl⟩ := w430315.v361618 v (w504903 v)
    rw [h2] at w573381
    exact ⟨a, fun i => (Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)).trans w573381, rfl⟩
  obtain ⟨q, hq, rfl⟩ := co p hp
  have mem : ∀ g ∈ w502884 G V, ∃ (v : Fin (r + 1) → K) (v' a : K), (∀ i, v i ∈ V) ∧ v' ∈ V ∧ a ∈ V ∧ g =
      ∑ i, (u * (v i + v' * algebraMap Ω K (q i) / x)) • up K ((m b * ε) i) + a • (w, u * θ * x) := fun g hg => by
    rw [w502884, hs] at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨v, w573381, rfl⟩ | rfl | rfl
      · obtain ⟨a, ha, rfl⟩ := co v w573381
        exact ⟨_, 0, 0, fun i => hV _ (ha i), zero_mem _, zero_mem _, by
          beta_reduce
          rw [w794261 a (m b * ε)]
          simp [Finset.smul_sum, smul_smul, -algebraMap_smul]⟩
      · exact ⟨0, 1, 0, fun _ => zero_mem _, one_mem _, zero_mem _, by
          rw [w794261 q (m b * ε)]
          simp [Finset.smul_sum, smul_smul, div_mul_eq_mul_div, mul_div_assoc, -algebraMap_smul]⟩
      · exact ⟨0, 0, 1, fun _ => zero_mem _, zero_mem _, one_mem _, by simp⟩
    | zero => exact ⟨0, 0, 0, fun _ => zero_mem _, zero_mem _, zero_mem _, by simp⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨v, v', a, p1, p2, w042049, rfl⟩ := hg
      obtain ⟨y, y', a', w087246, w105579, w358612, rfl⟩ := hg'
      refine ⟨v + y, v' + y', a + a', fun i => add_mem (p1 i) (w087246 i), add_mem p2 w105579, add_mem w042049 w358612, ?_⟩
      rw [add_add_add_comm, ← add_smul, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, Pi.add_apply]; congr 1; ring
    | smul s g _ hg =>
      obtain ⟨v, v', a, p1, p2, w042049, rfl⟩ := hg
      refine ⟨fun i => s * v i, s * v', s * a, fun i => mul_mem s.2 (p1 i), mul_mem s.2 p2, mul_mem s.2 w042049, ?_⟩
      rw [show ∀ g : w467740 K (r + 1), s • g = (s : K) • g from fun _ => rfl, smul_add, smul_smul, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
  have snd : ∀ (n : Fin (r + 1) → K) a, (∑ i, n i • up K ((m b * ε) i) + a • (w, u * θ * x)).2 = a * (u * θ * x) :=
    fun n a => by simp [Prod.snd_sum, up]
  have w118748 : u * θ * x ≠ 0 := mul_ne_zero (mul_ne_zero u0 w010263) x0
  have lead : ∀ (i : Fin (r + 1)) u', w813283 G e V i.castSucc u' → ∃ (v : Fin (r + 1) → K) (v' : K), (∀ i, v i ∈ V) ∧
      v' ∈ V ∧ (∀ j, i < j → v j + v' * algebraMap Ω K (q j) / x = 0) ∧
        u' = u * (v i + v' * algebraMap Ω K (q i) / x) * algebraMap Ω K (m b i i) := by
    rintro i _ ⟨g, hg, z, rfl⟩
    obtain ⟨v, v', a, p1, p2, -, rfl⟩ := mem g hg
    obtain rfl : a = 0 := (mul_eq_zero.1 ((snd _ a).symm.trans
      ((w103019 he _).symm.trans (z _ (Fin.castSucc_lt_last i))))).resolve_right w118748
    simp only [zero_smul, add_zero, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at z ⊢
    obtain ⟨t1, t2⟩ := w881442 (fun i j => algebraMap Ω K (m b i j)) (fun i j e => by simp [h1 i j e]) hd' _ i
      fun j hj => by simpa only [w820304 he] using z j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
    exact ⟨v, v', p1, p2, fun j hj => (mul_eq_zero.1 (t1 j hj)).resolve_left u0, by simpa only [w820304 he] using t2⟩
  have w938384 : ∀ i : Fin (r + 1), w813283 G e V i.castSucc (u * algebraMap Ω K (m b i i)) := fun i => by
    refine ⟨u • up K ((m b * ε) i), ?_, fun j => ?_, by simp [w820304 he]⟩
    · rw [w502884, hs]
      exact Submodule.subset_span (.inl ⟨_, (h2.apply i).le, rfl⟩)
    · refine Fin.lastCases (fun _ => by simp [w103019 he, up]) (fun j hj => ?_) j
      simp [w820304 he, h1 i j (Fin.castSucc_lt_castSucc_iff.1 hj)]
  have back : ∀ N u', v893965 (N - D) V u' → v893965 N V (u' * u) := fun N u' h => by
    simpa using ((g2 _ _ h).2.2.2 _ _ hu).1
  have low : ∀ (i : Fin (r + 1)) u', v893965 (M i.castSucc - D) V u' → algebraMap Ω K (m b i i) / u' ∈ V := fun i u' h => by
    have := hM.2 V ho _ _ _ (back _ _ h) (w938384 i)
    rwa [mul_comm u', mul_div_mul_left _ _ u0] at this
  refine ⟨fun u' => ?_, fun i u' => ⟨low i u', fun h => ?_⟩, fun a ha ha' i => ?_⟩
  · obtain ⟨u₁, hu₁⟩ := ex (M (.last _))
    have e1 : V.valuation (u * θ * x) ≤ V.valuation u₁ := (v759039 V (g2 _ _ hu₁).1).2 <| hM.2 V ho _ _ _ hu₁
      ⟨(w, u * θ * x), by rw [w502884, hs]; exact Submodule.subset_span (.inr (.inr rfl)),
        fun j hj => absurd hj (Fin.le_last j).not_gt, w103019 he _⟩
    obtain ⟨g, hg, -, e2⟩ := hM.1 V ho _ _ hu₁
    obtain ⟨v, v', a, -, -, w042049, rfl⟩ := mem g hg
    rw [w103019 he, snd] at e2
    have w694113 : V.valuation u₁ ≤ V.valuation (u * θ * x) := (v759039 V w118748).2 (by rwa [← e2, mul_div_cancel_right₀ _ w118748])
    have a1 := ((g2 _ _ (((g2 _ _ hu₁).2.2.1 _).2 (le_antisymm e1 w694113))).2.2.2 _ _ hu).2
    have a2 := ((g2 _ _ hθ).2.2.2 _ _ hx).1
    rw [mul_assoc, mul_div_cancel_left₀ _ u0] at a1
    rw [(g2 _ _ a1).2.2.1, sub_eq_add_neg w859874, (g2 _ _ a2).2.2.1]
  · have a1 := (g2 _ _ ((g2 _ _ h).2.2.2 _ _ hx).1).2.1
    rw [show -(w418122 - (M i.castSucc - D) + -w418122) = M i.castSucc - D by abel] at a1
    obtain ⟨v, v', p1, p2, -, e1⟩ := lead i _ (hM.1 V ho _ _ (back _ _ a1))
    have w060285 := (g2 _ _ h).1
    have : algebraMap Ω K (m b i i)⁻¹ / u' = x * v i + v' * algebraMap Ω K (q i) := by
      have := hd' i
      rw [map_inv₀]
      field_simp at e1 ⊢
      linear_combination e1
    exact this ▸ add_mem (mul_mem xV (p1 i)) (mul_mem p2 (hV _ (hq i)))
  · obtain ⟨u', hu'⟩ := ex (M i.castSucc.castSucc - D)
    obtain ⟨v, v', p1, p2, z, e1⟩ := lead _ _ (hM.1 V ho _ _ (back _ _ hu'))
    have key : v' * algebraMap Ω K (q i.castSucc) / x ∈ V := by
      by_cases hb1 : b.1 a = 1
      · have := ((g2 _ _ hx).2.2.1 _).1 (g2 _ _ (ha' hb1)).2.1
        rw [div_eq_mul_one_div]
        exact mul_mem (mul_mem p2 (hV _ (hq _))) ((v759039 V x0).1 (by simpa using this.le))
      by_cases q0 : q i.castSucc = 0
      · simp [q0]
      have c0 : c ≠ 0 := by
        rintro rfl
        exact q0 (Fintype.linearIndependent_iff.1 h2.v548843 q (by simpa using hc) _)
      have le : b.1 (q i.castSucc) ≤ b.1 (q (.last r)) := by
        have w573381 : -c⁻¹ • ∑ j : Fin r, q j.castSucc • (m b * ε) j.castSucc ∈
            Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc) := by
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
          rw [show (m b * ε) j.castSucc = ∑ l, m b j.castSucc l • ε l from funext fun j => by simp [Matrix.mul_apply],
            Fin.sum_univ_castSucc, h1 _ _ (Fin.castSucc_lt_last j), zero_smul, add_zero]
          exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
        have := mul_le_mul_right (ha b hb1 p₀ hp₀ _ w573381) (b.1 c)
        rw [← h2.smul c (w504903 _), ← h2.smul c (w504903 _), smul_add, ← hc, smul_smul, mul_neg, mul_inv_cancel₀ c0, h2,
          Fin.sum_univ_castSucc, neg_one_smul, add_neg_cancel_comm, h2.smul _ (w504903 _), h2.apply, mul_one] at this
        exact (Finset.le_sup (f := fun i => b.1 (q i)) (Finset.mem_univ _)).trans this
      have w702372 : q (.last r) ≠ 0 := fun e => q0 (by simpa [e] using le)
      have w796452 : algebraMap Ω K (q (.last r)) ≠ 0 := by simpa using w702372
      have : v' * algebraMap Ω K (q i.castSucc) / x = -v (.last r) * algebraMap Ω K (q i.castSucc / q (.last r)) := by
        rw [eq_neg_of_add_eq_zero_left (z _ (Fin.castSucc_lt_last i)), map_div₀]
        field_simp
      rw [this]
      exact mul_mem (neg_mem (p1 _)) (hV _ (by rw [map_div₀]; exact div_le_one_of_le₀ le zero_le))
    refine ((g2 _ _ hu').2.2.1 _).2 (le_antisymm ((v759039 V (g2 _ _ hu').1).2 (low _ _ hu')) ((v759039 V (hd' _)).2 ?_))
    rw [mul_comm u', mul_assoc] at e1
    rw [mul_left_cancel₀ u0 e1, mul_div_cancel_right₀ _ (hd' _)]
    exact add_mem (p1 _) key

end w439130.w893729.v024315
