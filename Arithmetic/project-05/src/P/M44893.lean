module
public import P.M62262

@[expose] public section

noncomputable section

namespace w387988.w206840

open MvPolynomial w000119 w804548

variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d) (β : F)

private theorem w512506 {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.w633258 β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.w633258 β j)) ≠ 0) : ∃ τ, f.w344686 β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.w633258 β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, w551961, w884887⟩ : ∃ τ, aeval ![a, 1] (f.w633258 β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.w633258 β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have w918447 : τ ≤ j := not_lt.mp fun h => w884887 j h h0
  refine ⟨τ, ⟨w551961, w884887⟩, fun w579870 => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.w014778 τ e) with hy
  have w865456 : y ≠ 0 := by rw [hy, w749381]; exact w913783 f τ hx
  have w928946 : y 0 = algebraMap F _ β * y 1 := by
    have := w551961
    simp only [w633258, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => w865456 (by funext e; fin_cases e <;> simp [w928946, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.w633258 β (j - τ)) = 0 := by
    have := h0
    rwa [hj, w464349, aeval_bind₁] at this
  have hfac := (w085167 (Ψ := f.w014778 τ) (f.w749813 β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.w014778 τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.w014778 τ 1)) = 0 := by
    simp only [w633258, map_sub, pderiv_C_mul, map_mul, aeval_C] at w579870
    rw [w928946]
    linear_combination y 1 * w579870
  rw [hW, mul_zero, ← w464349, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem w084445 {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.w689194 β j x) : ∃ τ, f.w344686 β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.w749813 β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, w465852 hG] at h0
  rw [hx, w465852 hG.pderiv] at hk
  have w918091 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine w512506 f β w918091 fun w579870 => ?_
  have he := w956203 hG ![x 0 / x 1, 1]
  rw [w918091, mul_zero, w579870, mul_zero, zero_add] at he
  have w681963 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.w633258 β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [w579870])
  · exact hk (by simp [w681963])

private theorem w429326 (τ : ℕ) : {a | f.w344686 β τ a}.Finite := by
  by_cases hP : w754557 (f.w633258 β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← w250685, ← w006758, hP]
    simp
  · refine ((w754557 (f.w633258 β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, w250685]
    exact ⟨hP, ha.1.1⟩

private theorem w436451 (w266278 : f.w414736 β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.w344686 β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have w307765 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.w689194 β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have w146387 : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 w146387] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff w146387]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ w146387
  refine ((w266278.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => w429326 f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := w084445 f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem w173224 {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.w689194 β (s + 1) x) : f.w689194 β s (f.w237381 x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.w633258 β (s + 1) = bind₁ f.form (f.w633258 β s) := by
    rw [w464349, w595807]
  have w000881 : ∀ G, aeval x (bind₁ f.form G) = aeval (f.w237381 x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← w000881, ← hT]; exact h0, ?_⟩
  by_contra! w264725
  apply hk
  rw [hT, w209786]
  simp [Fin.sum_univ_two, w000881, w264725]

private theorem w533169 {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.w689194 β (s + k) x) : f.w689194 β s (f.w237381^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (w173224 f β h)

theorem w049813 : w072285 := by
  intro F _ _ d f β _ w266278 i
  obtain ⟨j, hj, a, ha⟩ := w436451 f β w266278 i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.w237381^[k] ![a, 1], w913783 f k hx,
    w533169 f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [w096583]
  exact ha.1.2 _ (by omega)

end w387988.w206840
