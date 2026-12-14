import P.M80970

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959
open w357961.w560388.w574028 (ex)

namespace w626711

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem w449268 {ω ω' : ι → ℝ} {a : v174850 dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    v957260 p ω a = v957260 p ω' a := by
  simp only [v957260, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v w573381 => by rw [h v w573381]

omit [Fact p.Prime] in
theorem w804728 (a : v174850 dep) : v957260 p (0 : ι → ℝ) a = 0 := by
  simp [v957260, Finsupp.weight_apply, Finsupp.sum]

theorem w559265 {K : Type} [Field K] (ω : ι → ℝ) (a : v174850 dep) {γ : ℝ} (h : v957260 p ω a ≤ γ) :
    (monomial a (1 : K) : v129527 K dep) ∈ w271546 p dep K ω γ :=
  w606670.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem w497118 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h
end deg

def w118198 {r m : ℕ} (w : v973332 (w049505 r m)) : v973332 (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = v574918.w277002 then 1 else 0, w.1.2), w.2⟩

theorem w872355 (p : ℕ) {r m : ℕ} (A : v174850 (w049505 r m)) :
    v957260 p (1 : Fin 7 → ℝ) (Finsupp.mapDomain w118198 A) = v957260 p (1 : v574918 r → ℝ) A := by
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 w066881; exact add_smul _ _ _

def w926895 (p r m : ℕ) : v174850 (w049505 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (w602648 (v574918.u v j)) ((ex r j - 1) * p ^ m)

theorem w208942 {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (w602648 (m := m) (v574918.u v' j') : v973332 (w049505 r m)) = w602648 (v574918.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : v973332 (w049505 r m) => w.1.1) h
    simpa [w602648] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem w527366 (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    w926895 p r m (w602648 (v574918.u v j)) = (ex r j - 1) * p ^ m := by
  simp [w926895, Finsupp.finsetSum_apply, Finsupp.single_apply, w208942, ite_and]

theorem w879489 (p : ℕ) {r m : ℕ} (w : v973332 (w049505 r m)) (hw : ∀ v j, w602648 (v574918.u v j) ≠ w) :
    w926895 p r m w = 0 := by
  simp [w926895, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem w700717 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    w199037 p (w049505 r m) K (map (Int.castRingHom K) (w464261 r)) = monomial (w926895 p r m) 1 := by
  simp only [w926895, monomial_sum_one, ← X_pow_eq_monomial, w464261, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [w199037, aeval_X, w317477, WittVector.coeff_mk, w049505, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end w626711

open w626711 in
theorem w590832 : w004602 := by
  intro hR w965514 p _ r s l m k Q hr hl hk w146387 w554068 w512847
  obtain ⟨h1, h2, h3, h4, h5⟩ := w965514 p r m hr
  set D1 : ℝ := ((2 * w355979 m * (l + s) : ℕ) : ℝ) with hD1
  set w400965 : ℕ := w355979 m * (l - (2 * s + 1)) with w161631
  have w367731 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have w977972 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have w110434 : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have w736210 : (w400965 : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show w400965 ≤ 2 * w355979 m * (l + s) by
      calc w400965 ≤ w355979 m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * w355979 m * (l + s) := by ring)
  have w966832 : ((w932453 r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [w932453]; push_cast; ring
  have w058584 : ((w932453 r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * w355979 m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have w578897 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold w932453
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold w355979; positivity)) (by omega))
  have w047994 : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have w288570 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have w313712 : ∀ l' : v574918 r, (0 : ℝ) ≤ (1 : v574918 r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : v174850 (w049505 r m), (∀ w ∈ b.support, w.1.1 ∉ ({v574918.v604374, v574918.w277002} : Finset (v574918 r))) →
      w028712 p (w357961.w080701.w702044 p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (w028712 p (w357961.w080701.w702044 p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (v574918.v604374 : v574918 r) ≠ v574918.w277002 := by simp [v574918.v604374, v574918.w277002]
  have key : ∀ a ∈ (w307392 p (w357961.w080701.w702044 p) r m Q).support,
      w028712 p (w357961.w080701.w702044 p) r m (monomial a 1) ∈
        (Submodule.span (w357961.w080701.w702044 p) {w569591 p _ r m v574918.v034202 ^ w400965} ⊔
          w635708 p (w357961.w080701.w702044 p) r m k) * w271546 p (w049505 r m) _ 1 (w932453 r s l m) := by
    intro a ha
    obtain ⟨hs1, w344415⟩ := h5 _ _ Q hD0 w146387 w554068
    have w916410 := w606670.1 hs1 a ha
    have w583928 := w606670.1 w344415 a ha
    rw [hx] at w916410
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({v574918.v604374, v574918.w277002} : Finset (v574918 r))) := ⟨_, rfl⟩
    obtain ⟨R, w726349⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({v574918.v604374, v574918.w277002} : Finset (v574918 r))) := ⟨_, rfl⟩
    have w390337 : A + R = a := by rw [hA, w726349]; exact Finsupp.filter_pos_add_filter_neg a _
    have w450642 : ∀ w ∈ A.support, w.1.1 ∈ ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have w435232 : ∀ w ∈ R.support, w.1.1 ∉ ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) := by
      intro w hw; rw [w726349, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have w025611 : v957260 p 1 A = v957260 p (w502878 {v574918.v604374, v574918.w277002}) a := by
      rw [← w390337, w763942, w449268 (ω' := 0) (a := R) (fun w hw => by simp [w502878, w435232 w hw]),
        w804728, add_zero]
      exact w449268 fun w hw => by simp [w502878, w450642 w hw]
    have w264436 : v957260 p 1 a = v957260 p 1 A + v957260 p 1 R := by rw [← w390337, w763942]
    have w306050 : 0 ≤ v957260 p 1 A := w073840 w313712 A
    have w724092 : 0 ≤ v957260 p 1 R := w073840 w313712 R
    have w143579 : v957260 p 1 A ≤ D1 := w025611 ▸ w583928
    have hsplit : w028712 p (w357961.w080701.w702044 p) r m (monomial a 1) =
        w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : w357961.w080701.w702044 p) : v129527 (w357961.w080701.w702044 p) (w049505 r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, w390337]
      rw [this, map_mul, hfix R w435232]
    have w200117 : w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) ∈
        w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 (6 * r ^ 4 * v957260 p 1 A) :=
      h4 _ _ w306050 (w559265 _ _ le_rfl)
    have w397073 : ev (w357961.w080701.w702044 p) (fun _ : Fin 7 => m + 1) (w479220 p (w357961.w080701.w702044 p) r m)
        (monomial (Finsupp.mapDomain w118198 A) 1) = w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (w028712 p (w357961.w080701.w702044 p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := w450642 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((w479220 p _ r m (w118198 w).1.1).coeff w.1.2) ^ A w = w028712 p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have w503105 : w = (⟨(v574918.v604374, w.1.2), w.2⟩ : v973332 (w049505 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← w503105] at e
          rw [e]
          simp only [w118198, hy, if_neg hab]
        · have w503105 : w = (⟨(v574918.w277002, w.1.2), w.2⟩ : v973332 (w049505 r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← w503105] at e
          rw [e]
          simp only [w118198, hy, if_true]
      · intro b; simp
      · intro b m1 w066881; exact pow_add _ _ _

    rcases w512847 a ha with hz | hz
    ·
      have hmem : w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) ∈ w635708 p (w357961.w080701.w702044 p) r m k := by
        rw [← w397073]
        unfold w635708 w783971
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain w118198 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact w910113.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), w872355, w025611]; exact hz
        · refine w559265 _ _ ?_
          rw [w872355]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (w559265 _ _ ?_)
      linarith
    ·
      obtain ⟨g, w799495⟩ : ∃ g, g = w199037 p (w049505 r m) (w357961.w080701.w702044 p) (map (Int.castRingHom _) (w464261 r)) :=
        ⟨_, rfl⟩
      have hle : w400965 • w926895 p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, w602648 (v574918.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [w527366, w726349, Finsupp.filter_apply, if_pos (by simp [w602648])]
          by_cases he : 2 ≤ ex r j
          · calc w400965 * ((ex r j - 1) * p ^ m) = (ex r j - 1) * w400965 * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [w879489 p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - w400965 • w926895 p r m := ⟨_, rfl⟩
      have w484472 : w400965 • w926895 p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have w378552 : (monomial R (1 : w357961.w080701.w702044 p) : v129527 (w357961.w080701.w702044 p) (w049505 r m)) =
          g ^ w400965 * monomial R' 1 := by
        rw [w799495, w700717, monomial_pow, one_pow, monomial_mul, one_mul, w484472]
      have w214359 : v957260 p 1 R = w400965 * v957260 p 1 (w926895 p r m) + v957260 p 1 R' := by
        rw [← w484472, w763942]
        simp only [v957260, map_nsmul, nsmul_eq_mul]
      have w226871 : 0 ≤ v957260 p 1 (w926895 p r m) := w073840 w313712 _
      have w172803 : 0 ≤ v957260 p 1 R' := w073840 w313712 _
      have w061242 : w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 ∈ w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 1 := by
        have := w952297 (p := p) (dep := w049505 r m) (K := w357961.w080701.w702044 p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (w357961.w080701.w702044 p) (v574918.v034202 : v574918 r))
        exact w606670.2 fun b hb => by rw [w423200.1 this b hb]; simp
      have hg : g ∈ w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 (v957260 p 1 (w926895 p r m)) := by
        rw [w799495, w700717]; exact w559265 _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range w400965, w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 ^ i * g ^ (w400965 - 1 - i) :=
        ⟨_, rfl⟩
      have w969259 : S * (w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 - g) = w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 ^ w400965 - g ^ w400965 := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have w911580 : S ∈ w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 (w400965 + w400965 * v957260 p 1 (w926895 p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i w368838 => ?_
        have hi' : i < w400965 := Finset.mem_range.1 w368838
        refine w497118 ?_ (w294710 (w539713 w061242 i) (w539713 hg (w400965 - 1 - i)))
        have e1 : (i : ℝ) ≤ w400965 := by exact_mod_cast hi'.le
        have e2 : ((w400965 - 1 - i : ℕ) : ℝ) ≤ w400965 := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have w694113 := mul_le_mul_of_nonneg_right e2 w226871
        linarith
      have hrel : w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 - g ∈ w635708 p (w357961.w080701.w702044 p) r m k := by
        have := hR p r m k 6 w578897
        have w727708 : rel r 6 = X v574918.v034202 - w464261 r := rfl
        rw [w727708] at this
        simp only [map_sub, map_X] at this
        rw [w799495]
        exact this
      have hc : w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) * monomial R' 1 ∈
          w271546 p (w049505 r m) (w357961.w080701.w702044 p) 1 (6 * r ^ 4 * v957260 p 1 A + v957260 p 1 R') :=
        w294710 w200117 (w559265 _ _ le_rfl)
      have heq : w028712 p (w357961.w080701.w702044 p) r m (monomial a 1) =
          w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 ^ w400965 * (w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) * monomial R' 1) -
          (w569591 p (w357961.w080701.w702044 p) r m v574918.v034202 - g) *
            (S * (w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, w378552]
        linear_combination (w028712 p (w357961.w080701.w702044 p) r m (monomial A 1) * monomial R' 1) * w969259
      have w413276 : 6 * (r : ℝ) ^ 4 * v957260 p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left w143579 (by positivity)
      have w565278 : (6 * (r : ℝ) ^ 4 - 1) * v957260 p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left w143579 (by linarith)
      have w904834 : 0 ≤ (w400965 : ℝ) * v957260 p 1 (w926895 p r m) := mul_nonneg (Nat.cast_nonneg _) w226871
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (w497118 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (w497118 ?_ (w294710 w911580 hc)))
      · rw [w966832]; nlinarith
      · rw [w966832]; nlinarith
  rw [← h1 Q, (w307392 p (w357961.w080701.w702044 p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have w295639 : (monomial a ((w307392 p (w357961.w080701.w702044 p) r m Q).coeff a) : v129527 (w357961.w080701.w702044 p) (w049505 r m)) =
      (w307392 p (w357961.w080701.w702044 p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [w295639, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end w439130.A
