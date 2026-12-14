import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w491395 : w415993 := by
  intro G w048310 w833363 w144644 L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have hV := hM.tow398337
  have g1 := fun i => ((w048310 L Ω F t hB X b).2 S M.tow815563 hV i).2.1
  obtain ⟨w629876, w693794, w487900, -⟩ := w833363 L Ω F t hB X b S M hM β
  obtain ⟨w633870, w485342, -⟩ := w144644 L Ω F t hB X b S M hM β
  obtain ⟨w538510, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz w487900
  have w499337 : ∀ x, M.Over x β → x.v494659 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.w931005) (e : Ω), M.v γ.1 u = 1 → γ.2.v494659 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.tow815563.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have w239942 : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.w286203 h1.le hle, hV.w692426 (b.v179990 l) hl, map_sub, map_one]
        ring
      have w575353 : γ.2.v494659 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.w252861 _ _ _ _ _ _ (γ.2.w133803 hC.w041664 _) (γ.2.w826404 zero_le_one h2)
      have r1 := γ.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        w239942 (r1 ▸ (γ.2.v089108 hC w575353).mpr (.inl h))
      have w080042 := (hV.w978195 (hV.w719955 h1.le hle)).mpr r2
      exact ⟨nz w080042, (hV.w374573 hC hR _ w080042).trans ((γ.2.v385516 hC r2 w575353).mp (r1 ▸ w239942)), fun _ => w080042⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.w597071 hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.w695162 hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.w224517 β).1 u = 1 ∧ (S.w224517 β).2.v494659 1 (M.red (S.w224517 β).1 u - 1) := by
    by_cases hβ : β ∈ S.v259673
    swap
    · rw [S.w104225.mp hβ]
      exact ⟨hu1, hu2⟩
    have w148394 : M.tow815563.o Ω β.1 β.2 (M.par β) = 1 := (hV.w374573 hC hR _ w487900).trans hx1
    have w981868 : M.tow815563.o Ω (S.w224517 β).1 (S.w224517 β).2 (M.par β) = -1 := by
      have := hM.w953710 hC hR g1 β hx0
      rw [(M.w858756 hC hx0 w538510.1).mpr (w485342 hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.v494659 0 a) → M.v β.1 a = 1 → M.tow815563.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.w224517 β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.w224517 β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have w425014 := (hV.w978195 h2.le).mp h2
      rw [hV.w374573 hC hR _ h2] at h3
      have e0 : β.2.v121985 (M.red β.1 a ^ N) = 0 := by rw [β.2.v182947 hC.w633397 w425014, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.w315292 _ _ _ hp.le w487900.le, hV.w297342 h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.v755959 hC.w633397, hx1] at e0
        exact one_ne_zero e0
      have w694113 := (hV.w978195 (hV.w924352 hp.le w487900.le)).mpr e2
      have w033666 := hM.w953710 hC hR g1 β (nz w694113)
      rw [if_pos hβ, hV.w374573 hC hR _ w694113, e1, β.2.w762136 hC (pow_ne_zero _ w425014) (by omega), e0,
        hV.w597071 hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), w981868] at w033666
      have w574061 := M.w943250 hC (nz w694113) fun x hx =>
        hC.w252861 _ _ _ _ _ _ (x.w433400 hC (h1 x hx) N) (w538510.1 x hx)
      omega
    have ou : M.tow815563.o Ω β.1 β.2 u = 0 := (hV.w374573 hC hR _ hu1).trans (β.2.w990165 hC hu2)
    have v2 : M.v (S.w224517 β).1 u = 1 := by
      have h1 := A u w499337 hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.w981085 hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.w105356 hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have w538570 := hM.w953710 hC hR g1 β hu
    rw [(M.w858756 hC hu w499337).mpr hu0, if_pos hβ, ou, zero_add, hV.w374573 hC hR _ v2] at w538570
    have s1 := (S.w224517 β).2.w424189 hC (a := M.red (S.w224517 β).1 u) (.inr w538570.le)
    generalize (S.w224517 β).2.val (M.red (S.w224517 β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.v328374 (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.v179990 l)
    have hle := (hV.ext (S.w224517 β).1 _).le.trans (b.v179990 l)
    rw [← hV.w369072, ← hV.w286203 v2.le hle] at s1
    have w907799 : ∀ x, M.Over x β → x.v494659 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.w305260 hC.w633397 hC.w252861 (w499337 x hx) (x.w133803 hC.w041664 _)
    have a3 := le_antisymm (hV.w719955 v2.le hle) (A _ w907799 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have w560602 := hM.w953710 hC hR g1 β a0
    have w531508 := s1.resolve_left ((hV.w978195 a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.w374573 hC hR _ a3] at w560602
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.v121985 a ≠ 0 := by
      by_contra h
      have := (M.w858756 hC a0 w907799).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, w066881⟩ := w629876 y hy
    obtain ⟨d1, d2, d3⟩ := w633870 _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, w487900, d1]; simp) (by
        rw [hV.w614318 hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.w614318 hC hR (g1 _) _ a0 hx0,
          hV.w105356 hC hR (g1 _) _ d0, hV.w374573 hC hR _ d1, d2, hx1, a1, w148394]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.w633397 _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.w633397 _ _ x _ _ a0 hx0,
        x.w926864 hC.w633397 d0, w485342 hβ x hx]
      have w575353 := (w907799 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := w538510.1 x hx
        have r2 := x.w133803 hC.w041664 (y.val (M.par β))
        have w080042 := (x.v385516 hC d0 (x.w305260 hC.w633397 hC.w252861 r1 r2)).mp (by
          rw [x.v701206 hC r1 r2, x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, sub_ne_zero]
          exact fun h => hxy ((w693794 _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.w224517 β) _ two.1 two.2 h).2.1
    have a3 := hM.w953710 hC hR g1 β a0
    have w560602 := M.w571649 hC a0 (fun y hy => y.w305260 hC.w633397 hC.w252861 (w499337 y hy) (y.w133803 hC.w041664 _)) hx
    have w531508 := (x.w424189 hC (w499337 x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end w439130.w902588.v349236
