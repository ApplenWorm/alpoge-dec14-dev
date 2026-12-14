import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {S : w753444 L}

theorem w337933 (hC : w325526) {b : Valuation Ω ℝ≥0} {M : w289150 Ω F S} (hM : w690427 b M) (β : S.w931005) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.w224517 β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.w224517 β) ^ (k + 1)) =
        M.par β * p + M.par (S.w224517 β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem v034165 : w403711 := by
  intro G w833363 w364312 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.w482450
  have hV := hM.tow398337
  obtain ⟨w629876, w693794, x1, w838305⟩ := w833363 L Ω F t hB X b S M hM β
  obtain ⟨w157512, -, w223984, y2⟩ := w833363 L Ω F t hB X b S M hM (S.w224517 β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.v259673
    · obtain ⟨c, -, h1, h2⟩ := w267866.v607117 hB b
        ((w607921 ((map_ne_zero (M.v (S.w224517 β).1)).mpr fun h => by simp [h] at x1)).mp (w838305 hβ).1)
      exact (w693794 c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (w693794 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.v494659 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.v494659 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, w911673⟩
    refine ⟨⟨hV.w924352 h1 h4, ?_⟩, fun x hx => ⟨hC.w252861 _ _ _ _ _ _ (h3 x hx).1 (w911673 x hx).1, ?_⟩⟩
    · rw [hV.w315292 _ _ _ h1 h4]
      exact ⟨hC.w252861 _ _ _ _ _ _ h2 h5, β.2.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h2 h5⟩
    · rw [x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (h3 x hx).1 (w911673 x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (w911673 x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, w911673⟩
    refine ⟨⟨hV.w585049 h1 h4, ?_⟩, fun x hx => ⟨x.w058150 hC.w633397 (h3 x hx).1 (w911673 x hx).1, ?_⟩⟩
    · rw [hV.w574632 _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.w058150 hC.w633397 h2 h5, β.2.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h2 h5⟩
    · have g1 := b.1.map_add_le (w911673 x hx).2.le (b.v179990 r)
      rw [sub_add_cancel] at g1
      rw [x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (h3 x hx).1 (w911673 x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (w911673 x hx).2 (b.v179990 l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.v494659 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.v494659 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.w252861 _ _ _ 0 _ _ (β.2.w826404 zero_le_one h2) (β.2.w133803 hC.w041664 l),
      β.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h2⟩, h3⟩
  have w220534 : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.w246212.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.w692426 (b.v179990 l) hl)))
      fun x _ => ⟨x.w133803 hC.w041664 e, by rwa [x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using w220534 1 (by simp)
      zero_mem' := by simpa using w220534 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := w220534 (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (w629876 x hx).1.1⟩⟩
  have hy : M.par (S.w224517 β) ∈ A := by
    by_cases hβ : β ∈ S.v259673
    swap
    · rwa [S.w104225.mp hβ]
    have h := (w607921 ((map_ne_zero (M.v (S.w224517 (S.w224517 β)).1)).mpr fun h => by simp [h] at w223984)).mp
      (y2 (S.w093545.mpr hβ)).1
    rw [S.w460929] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.w156057 _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.w506214.mpr hx), by simpa using (w157512 x (M.w506214.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := w364312 L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := w337933 hC hM β n hc A hx hy w220534
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (w220534 e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.w228450.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.w228450.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end w439130.w902588.v349236
