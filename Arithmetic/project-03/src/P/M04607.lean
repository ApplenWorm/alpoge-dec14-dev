module
public import P.M84126
public import P.M69819

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

section w302998
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem w358985 {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (w317477 p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : v973332 fun _ : ι => n) := by
  simp only [w317477, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem w908064 {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : w300491 p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : v973332 fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem w143506 {dep : ι → ℕ} (v : v973332 dep) : (X v : v129527 K dep) ∈ w548977 p dep K 1 (w269440 p v) := by
  refine w423200.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), v957260, Finsupp.weight_single]
  simp

private theorem w923681 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → v129527 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ w271546 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ w271546 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine w606670.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [v957260]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w294710 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem w351428 {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → v129527 K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ w548977 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ w548977 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine w423200.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [v957260]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w256183 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem w282860 {dep : ι → ℕ} {Q : v129527 K dep} {γ γ' : ℝ} (h : Q ∈ w271546 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ w271546 p dep K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

private def w833553 (n : ℕ) (l : ι) : {v : v973332 (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem w065666 [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : v973332 (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : v973332 (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : v973332 (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (w833553 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem w293825 [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : v973332 (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : v973332 (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : v973332 (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (w833553 n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem w497670 [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem w854047 [Fintype ι] {dep : ι → ℕ} (a : v174850 dep) :
    (monomial a (1 : K) : v129527 K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem w197916 [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : v174850 fun _ : ι => n) :
    (monomial a (1 : K) : v129527 K fun _ : ι => n) =
      (∏ j : Fin n, (w317477 p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : v973332 (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [w854047, w065666 n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [w358985 l j.2]
  exact rfl

private theorem w920253 {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    w269440 p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end w302998

private theorem w996488 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem w462220 (hW : w726315) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (w348608 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : v174850 fun _ : w502142 R => n) (w931121 : v957260 p 1 a ≤ E) (w535100 : (g : ℝ) + 1 ≤ v957260 p (w369643 R) a) :
    (monomial a (1 : w080701.w702044 p) : v129527 (w080701.w702044 p) fun _ : w502142 R => n) ∈
      (Submodule.span (w080701.w702044 p)
          {w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (w502142 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        w783971 p (w080701.w702044 p) n k (w881762 p n R F)) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inr (e, 1)) with w591657
  set ρ := w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inl 2) - W with w782590
  have hrel : w881762 p n R F (Sum.inr e) = ρ := by
    rw [w782590, w591657]
    simp [w881762, w549034]
  have w899388 : W + ρ = w317477 p (fun _ : w502142 R => n) (w080701.w702044 p) (Sum.inl 2) := by
    rw [w782590]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with w902749
  set w214359 : ℝ := ∑ v : {v : v973332 (fun _ : w502142 R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * w269440 p v.1
    with w236714
  have w679712 : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * w269440 p (dep := fun _ : w502142 R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [w902749]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w920253 hn]; ring
  have w795580 : v957260 p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + w214359 := by
    rw [w497670, w293825 n (Sum.inl 2), ← w679712, w236714]
    simp
  have w258830 : v957260 p (w369643 R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [w497670, w293825 n (Sum.inl 2), ← w679712]
    have h2 : ∑ v : {v : v973332 (fun _ : w502142 R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (w369643 R v.1.1.1 * w269440 p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [w369643, v.2]
    rw [h2, add_zero]
    simp [w369643]
  have hdR : 0 ≤ w214359 := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (w267481 (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + w214359 ≤ E := w795580 ▸ w931121
  have w469849 : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := w258830 ▸ w535100
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have w076856 : 0 ≤ E := by linarith
  have w029414 : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + w214359) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans w348608
  have w777427 : E ≤ k := by nlinarith
  have w762611 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 w469849
    exact_mod_cast h1
  have w595835 : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ w271546 p (fun _ : w502142 R => n)
      (w080701.w702044 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine w282860 (w923681 Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => w539713 (w868139 n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, w996488 hn]
    ring
  have w901686 : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ w271546 p (fun _ : w502142 R => n)
      (w080701.w702044 p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine w282860 (w923681 Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => w539713 (w775795 n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, w996488 hn]
    ring
  set w608293 := ∏ v : {v : v973332 (fun _ : w502142 R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : v129527 (w080701.w702044 p) fun _ : w502142 R => n) ^ a v.1 with w654890
  have w599816 : w608293 ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 w214359 :=
    w923681 _ _ _ fun v _ => w539713 (w606670.2 fun b hb => (w423200.1 (w143506 v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : w080701.w702044 p) : v129527 (w080701.w702044 p) fun _ : w502142 R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * w608293 := by
    rw [w899388, w654890]
    exact w197916 n (Sum.inl 2) a
  have w477261 := w356656 (K := w080701.w702044 p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have w961853 : 0 < n := by omega
  have w640775 : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (w502142 R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), w961853⟩ : v973332 fun _ : w502142 R => n) ^ p ^ (n - 1) := by
    simp only [w199037, map_X, aeval_X]
    rw [w358985 (Sum.inr (e, 0)) w961853] <;> exact rfl
  rw [w640775, hmono]
  revert w477261
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [w902749, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * w608293 =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * w608293) := by
      rw [Finset.prod_mul_distrib]; ring
    have w653301 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * w608293 ∈
        w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
      rw [hsplit]
      refine w282860 (w294710 (w901686 c) (w294710 (w595835 b) w599816)) ?_
      refine le_trans ?_ w029414
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + w214359) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + w214359 := by
        rw [← hN', add_div]; ring
      have h3 : w214359 ≤ ((e : ℕ) + 1 : ℝ) * w214359 := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set w511500 := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : v973332 fun _ : w689035 R => n) :
          v129527 (w080701.w702044 p) fun _ : w689035 R => n) ^ c i with w401650
        have w000881 : ev (w080701.w702044 p) (fun _ : w689035 R => n) (w881762 p n R F) w511500 =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [w401650, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, w908064, hrel]
        have hrm := w351428 (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          v973332 fun _ : w689035 R => n) : v129527 (w080701.w702044 p) fun _ : w689035 R => n) ^ c i)
          (fun i => (c i : ℝ) * w269440 p (dep := fun _ : w689035 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => w595802 (w143506 _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * w269440 p (dep := fun _ : w689035 R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [w920253 hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have w133564 : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have w112245 : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right w133564 hs0.le
          linarith
        rw [← w000881]
        refine Submodule.mem_map_of_mem (f := (ev (w080701.w702044 p) (fun _ : w689035 R => n)
          (w881762 p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact w910113.2 fun x hx => by rw [w423200.1 hrm x hx, hγ]; exact w112245
        · exact w606670.2 fun x hx => by rw [w423200.1 hrm x hx, hγ]; exact hle
      · refine w282860 (w294710 (w595835 b) w599816) ?_
        refine le_trans ?_ w029414
        have w369194 : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right w369194 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : w214359 ≤ ((e : ℕ) + 1 : ℝ) * w214359 := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : v973332 (fun _ : w502142 R => n) := ⟨(Sum.inr (e, 0), 0), w961853⟩ with w974897
      have hdvd : (X v0 : v129527 (w080701.w702044 p) fun _ : w502142 R => n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : v129527 (w080701.w702044 p) fun _ : w502142 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (w502142 R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : v129527 (w080701.w702044 p) fun _ : w502142 R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * w608293 =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * w608293) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine w590635 (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact w653301

theorem w387498 (hW : w726315) : w257447 := by
  intro p _ n k R F g e E P hn w348608 hP
  classical
  obtain ⟨w647901, w676923⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : w080701.w702044 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (w462220 hW F g e E hn w348608 a (w606670.1 w647901 a ha) (w910113.1 w676923 a ha))

end w439130.v447140
