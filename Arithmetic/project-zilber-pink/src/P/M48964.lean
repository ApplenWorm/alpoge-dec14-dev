import P.M29571

set_option autoImplicit false
noncomputable section
namespace w056784.w023567.w319228
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval X rename)
open w299695 (w524132 w731930 Le)
open w810138.w250134 (w418758)
open w228282.w642562 (w870640 w892880 w317680 v974390)
open w228282.w642562.w231710
open w056784.H (v337716)

theorem w140114 {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : w676963 Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : w676963 Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, w560602⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    w560602 _ (w100780 (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem w368444 {k : w870640} {z v : ι → k} (h : v ∈ w040741 Y z) : v337716 v ∈ w040741 Y (v337716 z) := fun f s h0 =>
  (w632286 (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((w632286 (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem w404615 {j : ι} (h : z j ≠ 0) (a : ℕ) : w269440 z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using w396567 (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, w837436, ih, w724294, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem w902076 (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    w269440 z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using w396567 (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, w837436, ih, w404615 (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem w229669 (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : w418758 (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact w418758.v122109
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((w418758.X _).pow _).mul ih).mono (by simp) (by simp)

theorem w721243 [Fintype κ] (h : v ∈ w040741 Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → w418758 (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (w229669 _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).v121055
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [w434880, w902076 _ h0, w902076 _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem w294977 [Fintype κ] (h : v ∈ w040741 Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := w721243 h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem w274158 {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem w269379 {τ : w300491 g} (h : τ ∈ w499241 g) {c₀ c₁ : w529675 g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : w317680 M τ c₀ z ≠ 0)
    (h1 : w317680 M τ c₁ z ≠ 0) (e : w529675 g M) :
    v974390 M τ c₀ z w e = w317680 M τ e z / w317680 M τ c₁ z * v974390 M τ c₀ z w c₁ + w317680 M τ c₁ z / w317680 M τ c₀ z * v974390 M τ c₁ z w e := by
  have k : ∀ c e : w529675 g M, w317680 M τ c z ≠ 0 → v974390 M τ c z w e = (deriv (fun s : ℂ => w317680 M τ e (z + s • w)) 0 * w317680 M τ c z -
      w317680 M τ e z * deriv (fun s : ℂ => w317680 M τ c (z + s • w)) 0) / w317680 M τ c z ^ 2 := fun c e hc => by
    have := ((w915305 h e z w 0).hasDerivAt.fun_div (w915305 h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem w165291 {Δ : w300491 (g + r)} {S : w300491 r} (h : Δ.IsSymm) (h0 : v918804 Δ = 0) (hS : S.IsSymm) :
    (Δ + v394629 g S).IsSymm ∧ v918804 (Δ + v394629 g S) = 0 ∧ ∀ o, w226452 (Δ + v394629 g S) o = w226452 Δ o ∧
      v546566 (Δ + v394629 g S) o = v546566 Δ o + v385319 S o := by
  have a2 : w476996 (Δ + v394629 g S) = w476996 Δ := by ext i j; simp [w476996, v394629]
  have a3 : (Δ + v394629 g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [v394629]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [w226452, a2, w226452], ?_⟩⟩
  · rw [← h0]; ext i j; simp [v918804, v394629]
  · simp only [v546566, a3, v385319, add_mulVec, dotProduct_add, add_div]

theorem w368298 (w855573 : w606822) : w719686 := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v w573381
  have hx : ∀ c j, v337716 D.x (c, j) = w902116 c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (v337716 v ∘ fun p => (D.c₀, .inl p)) (by
    have := w140114 (κ := fun o : Option (w529675 g M) => o.elim (w642562.w882505 M) (v455516 M (D.c₀.1 none) (v918804 D.T)))
      (w855573 _ _ k X' Y κ D.x st v w573381) (hN.trans ((w299695.w765902 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (v337716 D.x ∘ fun p => (D.c₀, .inl p)) = fun p => w228282.co M D.T p / w228282.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have w514042 : v337716 v ∈ w040741 (w731930 4 X') (v337716 D.x) := w368444 (w506208 (w920107.1 w573381) Sum.inr)
  have w482155 : ∀ (c : w217210 M D.T) o, w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (w210605 (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : w217210 M D.T) o b, v337716 D.x (c, .inl (o, b)) =
      w317680 M (v918804 D.T) b (w226452 D.T o) / w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o) := fun c o b => by
    rw [hx, w902116, Sum.elim_inl, w210605 ok.mem.1, w210605 ok.mem.1, mul_div_mul_right _ _ (w994896.w714227 _)]
  have w838305 : ∀ (c : w217210 M D.T) χ, v337716 D.x (c, .inr χ) = ∏ o, w228282.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have w862646 : ∀ (c : w217210 M D.T) χ, v337716 D.x (c, .inr χ) ≠ 0 := fun c χ =>
    w838305 c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have w314287 : 65536 ≤ N := ok.w641148
  have w752463 : Fintype.card (w570889 r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ w550987 g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ w731930 4 X' := (Le.add (Le.mul (Le.add (Le.v570375 hN) Le.v952775) (Le.v570375 hN)) Le.v952775 : Le 4 X' _) st.w641148
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ w731930 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, w570428⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : w217210 M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (v337716 D.x (c, .inr χ))⁻¹ * v337716 v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (w169090 M D.T Δ (c.1 o) o 0 0 - w169090 M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := w294977 w514042 (c, .inr χ) 1 (fun o : Option (w570889 r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) w314287)
      (Option.forall.2 ⟨le_trans (by norm_num) w314287, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ w752463))) (w862646 c χ)
      (Option.forall.2 ⟨w862646 _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (w482155 c o) (w482155 _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, w838305]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, w902116, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := w004481 ok.mem.2 (w226452 D.T o) (w226452 Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact w482155 _ o) (by rw [zero_smul, add_zero]; exact w482155 c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show v337716 v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), w169090, w169090, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := w294977 w514042 (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := w570889 r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (w752463.trans N.le_succ))) (w862646 _ _) (fun _ => w862646 _ _) (by
        rw [Finset.prod_coe_sort s fun μ => v337716 D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [w838305, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, w570428, w274158 (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * w169090 M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, w570428, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := w165010 (fun o : w570889 r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * v385319 S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, w694113⟩ := w165291 d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := w514042 (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (w943200.mono (Y := 2) ((((w418758.X _).mul (w418758.X _)).v121055 ((w418758.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (w482155 c o), sub_self])
    rw [w434880, w837436, w724294, w724294, w724294, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show v337716 v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show v337716 v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(w694113 _).1]
    refine mul_left_cancel₀ (div_ne_zero (w482155 c o) (w482155 D.c₀ o)) ?_
    have q := w269379 (show v918804 D.T ∈ w499241 g from ok.mem.2) (w226452 Δ o) (w482155 D.c₀ o) (w482155 c o) p
    change _ * v337716 v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, w169090 M D.T (Δ + v394629 g S) (c.1 o) o 0 0 = w169090 M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * v385319 S o := fun o => by
      rw [w169090, w169090, (w694113 o).1, (w694113 o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end w056784.w023567.w319228
