import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem w192016 {L : Type} [Field L] (G : L[X][X]) (n : ℕ) : ∀ v, w262278 G n v → w262278 (swap G) n v := by
  induction n with
  | zero => exact fun v _ => w784912 _ v
  | succ n ih =>
    intro v h
    rw [w156664] at h ⊢
    rw [Bivariate.swap_swap_apply]
    exact ⟨h.2.1, h.1, fun r hr => ih r (h.2.2.2 r hr), fun r hr => ih r (h.2.2.1 r hr)⟩

private theorem w254328 {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) {z : L × L} (hz : ev G z = 0) : ev H z = 0 := by
  obtain ⟨R, rfl⟩ := h
  unfold ev at hz ⊢
  rw [evalEval_mul, hz, zero_mul]

theorem w089285 : w420963 → w050044 → w570065 → w926895 → v014580 → w670005 := by
  intro w405799 w605979 w548892 e1 w734877 K L _ _ _ _ S w385834 w112154
  have one : ∀ (S : v232698 K L) (w385834 w131897 : L[X][X]), S.v818032 w385834 → S.w322395 w385834 w131897 → w166291 w131897 = 1 := by
    intro S w385834 w131897 hp hh
    obtain ⟨ρ, hρ⟩ := e1 K L S w385834 w131897 hp.1 hh
    by_contra h
    exact w734877 K L S w385834 w131897 w131897 ρ ρ ⟨hp, hh, hh, hρ, hρ, le_rfl, (mul_comm _ _).le, fun h' => h h'.1⟩
  have w169351 := fun G : L[X][X] => w605979 L S.P.m S.P.m 0 0 G 0
  have w481299 : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (w169351 G).2.2.2.2.2.2.1 (x, y)
  obtain ⟨Λ', hΛ⟩ := w405799 K L S.s S.s' S.P.p₀ S.Λ
  let S' : v232698 K L := ⟨S.P, S.U, S.s', S.s, Λ', S.A', S.A, S.X, S.t, S.hD, S.hU, hΛ ▸ S.hwt, S.hX, S.fits', S.w117456⟩
  have w570205 : S'.v818032 (swap w385834) :=
    ⟨⟨by simpa using w112154.1.1, (w169351 w385834).2.2.2.1.1 w112154.1.2.1, fun x hx =>
      ⟨(w481299 w385834 _ _).trans (w112154.1.2.2 x hx).1, (w481299 w385834 _ _).trans (w112154.1.2.2 x hx).2⟩⟩,
      fun x hx => ⟨w192016 _ _ _ (w112154.2 x hx).2, w192016 _ _ _ (w112154.2 x hx).1⟩⟩
  have one' : ∀ w131897, S.w322395 w385834 w131897 → w901615 w131897 = 1 := by
    intro w131897 hh
    rw [← (w169351 w131897).2.2.2.2.2.2.2.1]
    refine one S' (swap w385834) (swap w131897) w570205 ⟨(w169351 w131897).2.2.2.2.2.2.2.2.2.1 _ hh.1, _root_.map_dvd swap hh.2.1, ?_⟩
    refine hh.2.2.trans_le (card_le_card fun x hx => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (w481299 w131897 _ _).trans (mem_filter.1 hx).2⟩
  have assoc : ∀ O₁ O₂, S.w322395 w385834 O₁ → S.w322395 w385834 O₂ → Associated O₁ O₂ := by
    intro O₁ O₂ h₁ h₂
    obtain ⟨ρ₁, r₁⟩ := e1 K L S w385834 O₁ w112154.1 h₁
    obtain ⟨ρ₂, r₂⟩ := e1 K L S w385834 O₂ w112154.1 h₂
    have a₁ := one S w385834 O₁ w112154 h₁
    have a₂ := one S w385834 O₂ w112154 h₂
    have b₁ := one' O₁ h₁
    have b₂ := one' O₂ h₂
    by_contra h
    rcases le_total ρ₁ ρ₂ with r | r
    · exact w734877 K L S w385834 O₁ O₂ ρ₁ ρ₂ ⟨w112154, h₁, h₂, r₁, r₂, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2⟩
    · exact w734877 K L S w385834 O₂ O₁ ρ₂ ρ₁ ⟨w112154, h₂, h₁, r₂, r₁, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2.symm⟩
  obtain ⟨F, hF, cover, hfac⟩ := (w548892 L S.P.m w385834 w112154.1.1 w112154.1.2.1).1
  have hm := S.P.w078760
  have hN : S.P.m ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
    omega
  have w974096 : ((F.filter fun w131897 => ¬ S.w322395 w385834 w131897).biUnion S.on).card ≤ 2 * S.P.m * S.P.N := by
    refine (card_biUnion_le_card_mul _ _ S.P.N fun w131897 hO => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hF))
    obtain ⟨hO, hn⟩ := mem_filter.1 hO
    by_contra hc
    push Not at hc
    have inj : Function.Injective S.v201174 := fun a b h => S.s.injective (congrArg Prod.fst h)
    refine hn ⟨(hfac w131897 hO).2 ((S.on w131897).image S.v201174) ?_ ?_ ?_ ?_, (hfac w131897 hO).1, hc⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s.injective h]
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s'.injective h]
    · rw [card_image_of_injective _ inj]; omega
  have w361913 : ∀ X' : Finset K, (∀ w131897, S.w322395 w385834 w131897 → S.on w131897 ⊆ X') → S.X.card ≤ X'.card + 2 * S.P.m * S.P.N := by
    intro X' h
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le X' _).trans (Nat.add_le_add_left w974096 _))
    obtain ⟨w131897, hO, hz⟩ := cover _ (w112154.1.2.2 x hx).1
    have hon : x ∈ S.on w131897 := mem_filter.2 ⟨hx, hz⟩
    by_cases hh : S.w322395 w385834 w131897
    · exact mem_union_left _ (h w131897 hh hon)
    · exact mem_union_right _ (mem_biUnion.2 ⟨w131897, mem_filter.2 ⟨hO, hh⟩, hon⟩)
  by_cases hex : ∃ w131897, S.w322395 w385834 w131897
  · obtain ⟨w131897, hO⟩ := hex
    obtain ⟨w492105, dX⟩ := (w605979 L 1 1 0 0 w131897 0).2.2.2.2.2.1.1 ⟨(one S w385834 w131897 w112154 hO).le, (one' w131897 hO).le⟩
    have e : w131897 = C (C ((w131897.coeff 1).coeff 1) * X + C ((w131897.coeff 1).coeff 0)) * X +
        C (C ((w131897.coeff 0).coeff 1) * X + C ((w131897.coeff 0).coeff 0)) := by
      rw [← eq_X_add_C_of_natDegree_le_one (dX 1), ← eq_X_add_C_of_natDegree_le_one (dX 0)]
      exact eq_X_add_C_of_natDegree_le_one w492105
    refine ⟨(w131897.coeff 1).coeff 1, (w131897.coeff 0).coeff 1, (w131897.coeff 1).coeff 0, (w131897.coeff 0).coeff 0, ?_, S.on w131897,
      filter_subset _ _, w361913 _ fun O h x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,
        w254328 (assoc O w131897 h hO).dvd (mem_filter.1 hx).2⟩, fun x hx => ?_⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rw [h₁, h₂, h₃, h₄] at e
      exact hO.1.1.ne_zero (by simpa using e)
    · have h := (mem_filter.1 hx).2
      rw [e] at h
      simp only [ev, v232698.v201174, evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul, eval_C,
        eval_X] at h
      linear_combination h
  · exact ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, w361913 _ fun O h => absurd ⟨O, h⟩ hex,
      fun x hx => absurd hx (notMem_empty x)⟩

end w018216.v568754
