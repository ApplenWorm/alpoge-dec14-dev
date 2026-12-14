import P.M74477

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w056784.w023567
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval)
open w299695 (w524132 w731930)
open w810138.w250134 (w418758)
open w228282.w642562 (w870640 w892880 w317680 v974390 v720774)
open w228282.w642562.w231710
open w056784.H (w558988 v337716)

theorem w563048.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : w563048 y Y h) (b : w563048 y Y h') :
    w563048 y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, w418758.mono (w418758.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : w870640} {X α : Type} [Fintype X] [Fintype α] {D : w632472 g r M k X α} {δ : D.w648101 → k} {Δ : w300491 (g + r)}

theorem w632472.v364617.w766799 (ok : D.v364617 N) (t : D.w599387 δ Δ) (φ : D.Φ → k) (c : w217210 M D.T) (χ : X) : (D.v413562 δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (v720774 M (v918804 D.T) (c.1 o) (w226452 D.T o) (w226452 Δ o) - v720774 M (v918804 D.T) (D.c₀.1 none) 0 (w226452 Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.w636601 _ _ (w226452 Δ o) (ok.w286277 c o)).2, ← funext (ok.w846634 t o), ← funext (ok.w734224 c o),
    ← ok.w500458, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem w632472.v364617.w282168 (ok : D.v364617 N) (δ : D.w648101 → k) (c : w217210 M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.w511031 δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.v588512 c χ) _

theorem w632472.v364617.v164489 (ok : D.v364617 N) (t : D.w599387 δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, w226452 D.T o + (0 : ℂ) • w226452 Δ o = w226452 D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, v974390 M (v918804 D.T) (D.c₀.1 o) (w226452 D.T o) (w226452 Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.w636601 _ _ (w226452 Δ o) (ok.w286277 c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.w282168 δ D.c₀ χ).trans (h _))).resolve_left (ok.v588512 _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.w282168, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := w004481 (τ := v918804 D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.w286277 D.c₀ o) ((z0 o).symm ▸ ok.w286277 c o)
    rw [z0, a, mul_zero] at this
    rw [w169090, w169090, sub_eq_zero.1 this.symm]
end

theorem w138714 (flow : w641060) : w793860 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ w512847 st t hκ' hφ
  have τ : v918804 D.T ∈ w499241 g := ok.mem.2
  have w774495 : 65536 ≤ N := ok.w641148
  have w752463 := ok.w456981.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (w025305 ok.w641148 l).trans (w512847.trans ((w299695.w765902 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := w428814 g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (w920107.2 (w829952 (w512847.trans (w299695.w765902 4 Z)) (w920107.1 hφ)))
  have hΔ : Δ.IsSymm ∧ v918804 Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, w226452 D.T o + (0 : ℂ) • w226452 Δ o = w226452 D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, w317680 M (v918804 D.T) (D.c₀.1 o) (w226452 D.T o + (0 : ℂ) • w226452 Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.w286277 D.c₀ o
  have ci := w098676 D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ w550987 g r M X → ℂ := fun s => Sum.elim (v337716 D.a) (w321856 D.c₀.1 D.e D.T Δ S s)
  have w085608 : ∀ χ, ∑ o, D.e χ o * w169090 M D.T Δ (D.c₀.1 o) o (v385319 S o) 0 = D.w511031 δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, w169090, mul_zero, zero_mul]
  have w287158 : ∀ j, y 0 (.inr (w136914 j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (w136914 j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : w902116 D.c₀.1 D.e (w754461 D.T Δ S 0) j = D.x (D.c₀, j) := by rw [w486723, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (w764824 τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (w025333 _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, w085608, ok.w282168])
  have w135895 := congrFun (ok.w500458 0 0)
  have w220534 : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.w511031 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.w511031 δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact w220534 (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact w220534 (hκ ⟨.inr none, rfl⟩) fun _ => (w135895 none).symm
    · fin_cases i
      · exact w220534 (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (w135895 (some (0, c))).symm
      · exact w220534 (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (w135895 (some (1, c))).symm
      · cases b
        · exact w220534 (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact w220534 (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.w846634 t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), w287158 (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), w287158 (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), w085608 χ, (HasDerivAt.fun_sum fun o _ => (w277228 ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.w766799 t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact w220534 (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, w563048 y 1 (y · j) := fun j => w563048.v910903 ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, w563048 y Y h ∧ ∀ s, (∀ o, w317680 M (v918804 D.T) (D.c₀.1 o) (w226452 D.T o + s • w226452 Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, w563048 y Y h ∧ ∀ s, (∀ o, w317680 M (v918804 D.T) (D.c₀.1 o) (w226452 D.T o + s • w226452 Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, w563048.w318804 (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.w324956 t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (w135895 none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (w135895 (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (w135895 (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.w846634 t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => w226452 D.T o + s • w226452 Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (w764824 τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((w563048.v224196 (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (w025333 _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((w563048.v078602 Finset.univ fun o => (w563048.w318804 ((ok.e χ).2 o)).mul (w563048.v728589 (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((w563048.v224196 (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (w064944 _ _ ok.mem hΔ s1 ok.w636601 hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 w042049 using h1
  have w253539 : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.w511031 δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.w511031 δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    w253539 ▸ (w632286 (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((w299695.w765902 9 N).trans w512847)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, w042049, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (w506208 (w920107.1 hφ) e))) y w253539
    ((eventually_all.2 fun o => w584159 τ _ (w226452 Δ o) (ok.w286277 D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [w042049]; exact h2 j s hs)
  have w057762 : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id w136914) f) =
      aeval (R := ℤ) (Sum.elim (v337716 D.a) (w902116 D.c₀.1 D.e (w754461 D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf w085608 => by
    simp only [← w057762]
    exact K _ (w943200.mono (w100780 sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [w057762, w486723, w085608])))
  exact ok.v164489 t fun j => (w287158 j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end w056784.w023567
