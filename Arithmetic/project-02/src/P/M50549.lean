import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w075982 : w535920 := by
  intro w265480 K w779923 L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq w573381
  have cl := w265480.w482450
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.w785338 X n q = 0 from funext fun i => by simp [q0, w289150.w785338, hP.tow398337.w239868]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 w780697 w991243 using fun β => w779923 L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.v121985 (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.w428718 q0).1 ((w183966 cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have w465394 : ∀ β ∈ S.v259673, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.w093545.2 hβ))
  have mem : ∀ β ∈ S.v259673, q * M.gen X β ^ n ∈ M.v129527 β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [w465394 β hβ x hx] using low β x hx), a1 β ▸ w573381 _, a2 β ▸ w573381 _⟩
  have w875373 : ∀ β : S.w931005, M.w785338 X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.v121985 (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.v121985 (M.w785338 X n q β.1) + n * ((S.X β.1).K β.2 + S.w426872 β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [w991243 β (w573381 _), cl.w633397 _ _ _ _ _ h1 (u0 β), cl.w633397 _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.w674486 cl.w633397 (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have w161593 : ∀ β ∈ S.v259673, β.2.val (M.w785338 X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← w991243 β (w573381 _),
        β.2.v834441 cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), w780697 β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (w183966 cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨w575353, e⟩ := w875373 ⟨i, P⟩ h0
    suffices 0 ≤ P.v121985 (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.v892529 ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.w483589, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.w931005) ∈ S.v259673
    · rw [M.v069591 fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.w428718 w575353).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.tow398337.w978195 (a1 ⟨i, P⟩ ▸ w573381 i)).2 w575353
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.w104225.1 hβ, one_smul])
      have e2 := M.w923945 (v964276 Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, v432712 cl.w907986 a0, one_smul] at e1 e2
      have w694113 : M.v892529 ⟨i, P⟩ (v964276 Ω a + E) = M.v892529 ⟨i, P⟩ (v964276 Ω a) + M.v892529 ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← w694113]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, v432712 cl.w907986 a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.w093545.2 hβ
    rw [w161593 β hβ, w161593 _ hβ', hM.w901253 b.2.1 (mem β hβ), ← w877358.v210575 _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (w048352 hM (w812382 _) (mem _ hβ').2.1).2, (K.w140320 L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end w439130.w902588.w880667
