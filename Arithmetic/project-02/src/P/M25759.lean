import P.M01546
import P.M62950

noncomputable section

namespace w439130.w893729.w135607

open Module w902588 Val Loc
open scoped NNReal Classical

namespace w140933

variable {k : Type} [Field k] (v : Valuation k ℝ≥0) {r : ℕ}

theorem w547074 {a w : Fin r → k} {s : ℝ≥0} (ha : ∀ j, v (a j) ≤ 1) (hw : ∀ j, v (w j) ≤ s) :
    v (∑ j, a j * w j) ≤ s :=
  v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (ha j) (hw j)).trans (one_mul s).le

theorem v791119 (w : Fin r → k) (c : k) (hc : v c ≤ 1) (hw : ∀ j, v (w j) ≤ 1) :
    ∃ δ : Matrix (Fin r) (Fin r) k, (∀ i j, v (δ i j) ≤ 1) ∧ v c ≤ v δ.det ∧ ∀ i, v (∑ j, δ i j * w j) ≤ v c := by
  have one (i j : Fin r) : v ((1 : Matrix (Fin r) (Fin r) k) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases h : ∀ j, w j = 0
  · exact ⟨1, one, by simpa using hc, fun i => by simp [h]⟩
  obtain ⟨j₁, h₁⟩ := not_forall.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (w j)) ⟨j₁, Finset.mem_univ _⟩
  have m0 : v (w m) ≠ 0 := fun e => h₁ (v.zero_iff.mp (le_zero_iff.mp (e ▸ hm j₁ (Finset.mem_univ _))))
  have m1 : w m ≠ 0 := v.ne_zero_iff.mp m0
  refine ⟨Matrix.updateCol 1 m fun i => if i = m then c else -(w i / w m), fun i j => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hc
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) zero_le
    · exact one i j
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Matrix.updateCol_self,
      Finset.sum_congr rfl (g := fun j => if i = j then w j else 0) fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq]
    by_cases e : i = m
    · subst e
      simpa using mul_le_of_le_one_right zero_le (hw i)
    · simp [e, m1]

theorem kernel {ι : Type} (E : Finset ι) (w : ι → Fin r → k) (c : ι → k) (hc : ∀ β ∈ E, v (c β) ≤ 1)
    (hw : ∀ β ∈ E, ∀ j, v (w β j) ≤ 1) : ∃ γ : Matrix (Fin r) (Fin r) k, (∀ i j, v (γ i j) ≤ 1) ∧
      ∏ β ∈ E, v (c β) ≤ v γ.det ∧ ∀ β ∈ E, ∀ i, v (∑ j, γ i j * w β j) ≤ v (c β) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨δ, h1, h2, -⟩ := v791119 v (0 : Fin r → k) 1 (by simp) (by simp)
    exact ⟨δ, h1, by simpa using h2, by simp⟩
  | insert β E hβ ih =>
    obtain ⟨γ, g1, g2, w731638⟩ := ih (fun a h => hc a (Finset.mem_insert_of_mem h))
      fun a h => hw a (Finset.mem_insert_of_mem h)
    obtain ⟨δ, d1, d2, d3⟩ := v791119 v (fun i => ∑ j, γ i j * w β j) (c β) (hc β (Finset.mem_insert_self ..))
      fun i => w547074 v (g1 i) (hw β (Finset.mem_insert_self ..))
    have e (a i) : ∑ j, (δ * γ) i j * w a j = ∑ l, δ i l * ∑ j, γ l j * w a j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨δ * γ, fun i j => w547074 v (d1 i) fun l => g1 l j, ?_, fun a ha i => ?_⟩
    · rw [Finset.prod_insert hβ, Matrix.det_mul, map_mul]
      exact mul_le_mul' d2 g2
    · rw [e]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact d3 i
      · exact w547074 v (d1 i) (w731638 a ha)

theorem w547321 {L : Type} [Field L] (S : w753444 L) (hS : S.w252693) (f : S.w931005 → ℝ)
    (hf : ∀ β ∈ S.v259673, 0 < f β ∧ f (S.w224517 β) = f β) (E : Finset S.w931005) (hE : E ⊆ S.w076362) :
    ∑ β ∈ E, f β ≤ (∑ β ∈ S.v259673, f β) / 2 := by
  have h1 (β) (h : β ∈ E) : β ∈ S.v259673 ∧ 0 < S.d β.1 := Finset.mem_filter.mp (hE h)
  have hd : Disjoint E (E.image S.w224517) := Finset.disjoint_left.mpr fun β h h' => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h'
    exact (h1 γ hγ).2.ne' ((hS.2 γ (h1 γ hγ).1).mpr (h1 _ h).2)
  have h2 : ∑ β ∈ E ∪ E.image S.w224517, f β ≤ ∑ β ∈ S.v259673, f β := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun β h => ?_) fun β h _ => (hf β h).1.le
    rcases Finset.mem_union.mp h with h | h
    · exact (h1 β h).1
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
      exact S.w093545.mpr (h1 γ hγ).1
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => S.w818513 h,
    Finset.sum_congr rfl (f := fun β => f (S.w224517 β)) fun β h => (hf β (h1 β h).1).2] at h2
  linarith

theorem v044035 (T : v483322) (hb : w638648) (hm : w693077) (hs : w199237) (hp : Span) : v185394 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C b r e η hη he hon
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t hB C.X b hg (η / (2 * r + 1)) (by positivity)
  have hn (β) (h : β ∈ E) : β ∈ S.v259673 := (Finset.mem_filter.mp (hE.w755921.1 h)).1
  have hball (a : Fin r → Ω) (ha : ∀ j, b.1 (a j) ≤ 1) : ∑ j, a j • e j ∈ v142819 C.X b.1 32 :=
    ⟨he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      (hon a).trans_le (Finset.sup_le fun j _ => ha j)⟩
  have hO := (hb L Ω F t hB C.X b S M hM.pre 32).1
  have hlen (β) (h : β ∈ S.v259673) : 0 < M.v725453 β ∧ M.v725453 (S.w224517 β) = M.v725453 β :=
    (T.loc.coord L Ω F t hB C.X b S M hM.pre β).2.2.2 h
  choose! l _ hl using hm L Ω F t hB C.X b S M hM.pre
  choose c hc using fun β : S.w931005 => hM.group (S.w224517 β).1 (M.par β)
  have c0 (β) (h : β ∈ E) : b.1 (c β) ≠ 0 := fun e => by
    have := (hlen β (hn β h)).1
    rw [w289150.v725453, hc, e] at this
    simp [w553964] at this
  obtain ⟨γ, g1, g2, w731638⟩ := kernel b.1 E (fun β j => l β (e j * M.gen C.X β ^ 32)) c
    (fun β _ => hc β ▸ (hM.par β).1.2.2) fun β h j => by
      have h1 : e j ∈ v142819 C.X b.1 32 := by
        simpa [Pi.single_apply] using hball (Pi.single j 1) fun i => by
          rw [Pi.single_apply]
          split_ifs <;> simp
      have h2 := (hl β (hn β h) _ ((hO _).mp h1 β)).1
      have h3 := b.1.map_add_le h2.le (b.v179990 (M.ev β (e j * M.gen C.X β ^ 32)))
      rwa [sub_add_cancel] at h3
  have p0 : ∏ β ∈ E, b.1 (c β) ≠ 0 := Finset.prod_ne_zero_iff.mpr c0
  have w331914 : b.1 γ.det ≠ 0 := fun e => p0 (le_zero_iff.mp (e ▸ g2))
  have w310890 : b.1 μ ≠ 0 := b.1.ne_zero_iff.mpr hE.small.1
  refine ⟨μ ^ 2 • γ, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hE.small.1)) (b.1.ne_zero_iff.mp w331914)
  · have h1 : w553964 (b.1 γ.det) ≤ ∑ β ∈ E, M.v725453 β := by
      refine (w599189 (pos_iff_ne_zero.mpr p0) g2).trans_eq ?_
      rw [w158415 _ _ c0]
      exact Finset.sum_congr rfl fun β _ => by rw [w289150.v725453, hc]
    have h2 := w547321 S hE.w093986 M.v725453 hlen E hE.w755921.1
    have h3 : 0 < w553964 (b.1 μ) := (w607921 w310890).mpr hE.small.2
    rw [le_div_iff₀ (by positivity)] at hμ
    rw [Matrix.det_smul, map_mul, map_pow, map_pow, w309752 (pow_ne_zero _ (pow_ne_zero _ w310890)) w331914, w814998, w814998,
      (T.w537204.w439052 L Ω F t hB hg C).2.1 b S M hM hE.w093986, w289150.v333875, Fintype.card_fin]
    push_cast
    nlinarith
  · have := hp L Ω F t hB hg C.X b S M hM E μ hE _ (hball (γ i) (g1 i)) fun β h => by
      refine (hl β (hn β h) _ ((hO _).mp (hball (γ i) (g1 i)) β)).2.mpr ?_
      rw [hc, Finset.sum_mul, map_sum]
      simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using w731638 β h i
    simpa only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul] using this

end w140933

theorem index (T : v483322) : v185394 :=
  have w956106 := w389475 T
  have ideal := w714054 T
  have w320760 := w928076 T w956106 ideal (w654049 T ideal) (w274674 T)
  have w786734 := w582643 T
  have w214437 := w244124 T
  have w984797 := w646698 T w786734 w214437 (w013835 T w786734 w214437)
  have w578153 := w367594 T w956106 ideal (w441695 T ideal) (w538245 T w956106 ideal)
  have pick := w687634 T w956106 w320760 (w065153 T w596982 w956106 ideal w320760 w984797)
  w140933.v044035 T w956106 (w256304 T ideal) (w041241 T (w043430 T) (w653118 T (w109748 T.loc.skel)))
    (w932055 T w956106 ideal pick (w751233 T w956106 ideal w578153) (w435317 T w956106 ideal))

end w439130.w893729.w135607
