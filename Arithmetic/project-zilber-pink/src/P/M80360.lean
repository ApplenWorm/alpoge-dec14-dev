import P.M66790

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w794653
open MvPolynomial Matrix W W.w438850 w632733.A w926680.w386578

variable {A κ ι : Type} {β β' : ℝ} {d d' : ℕ}
theorem ex (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]
theorem w659326 (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, w134706 β (f i)) (c : s.card ≤ Real.exp β') : w134706 (β' + β) (∑ i ∈ s, f i) := by
  simpa using w249835.v957874 s 1 f h (by simpa using c)
theorem w742221 {x y : ℂ} (a : w134706 β x) (b : w134706 β y) : w134706 (2 + β) (x - y) := by
  have := w659326 (β := β) (β' := 2) Finset.univ (f := fun c : Bool => cond c x ((-1) ^ 1 * y))
    (fun i _ => by cases i; exacts [w249835.w524161 b 1, a]) (by simpa using ex 2)
  simpa [sub_eq_add_neg] using this
theorem w938261 {x : ℂ} (h : w134706 β (x ^ d)) (d0 : 0 < d) (b : 0 ≤ β) : w134706 β x := by
  refine ⟨IsIntegral.of_pow d0 h.1, fun σ => not_lt.1 fun c => (h.2 σ).not_gt (c.trans_le ?_)⟩
  rw [map_pow, norm_pow]
  exact le_self_pow₀ ((Real.one_le_exp b).trans c.le) d0.ne'
theorem w535857 {σ τ : Type} [Fintype ι] [Nonempty ι] {t : σ → ℂ} (t0 : t ≠ 0) {u : ι → τ → ℂ} (h : ∀ q, v413262 β (Sum.elim t (u q))) :
    v413262 (Fintype.card ι + Fintype.card ι * β) (Sum.elim t (∑ q, u q)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  replace hi : t i ≠ 0 := hi
  choose s s0 s1 using fun q => (h q).2
  have k : ∀ q x, w134706 β (s q * x) → w134706 (Fintype.card ι * β) ((∏ q, s q * t i) / t i * x) := fun q x hx => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), mul_right_comm, mul_div_cancel_right₀ _ hi, mul_right_comm]
    refine w249835.mono (w249835.mul hx (w249835.v227210 _ _ (fun _ => β) fun q _ => s1 q (.inl i))) (le_of_eq ?_)
    rw [Finset.add_sum_erase _ (fun _ => β) (Finset.mem_univ q)]
    simp
  refine ⟨fun e => hi (congrFun e (.inl i)), _, div_ne_zero ((Finset.prod_ne_zero_iff (s := .univ)).2 fun q _ => mul_ne_zero (s0 q) hi) hi, ?_⟩
  rintro (j | j)
  · exact w249835.mono (k (Classical.arbitrary ι) _ (s1 _ (.inl j))) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Sum.elim_inr, Finset.sum_apply, Finset.mul_sum]
    exact w659326 _ (fun q _ => k q _ (s1 q (.inr j))) (ex _)
theorem w132122 {σ τ : Type} {t t' : σ → ℂ} (t0 : t ≠ 0) (t1 : t' ≠ 0) {u : τ → ℂ} {J : ℂ} (w847787 : J ≠ 0) (k : ℕ)
    (h : v413262 β (Sum.elim (fun i => t' i ^ k) u)) (h' : v413262 β' (Sum.elim t' (J • t))) :
    v413262 (β + k * β') (Sum.elim (fun i => t i ^ k) fun j => u j / J ^ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 t1
  obtain ⟨-, s, s0, s1⟩ := h
  obtain ⟨-, r, w575353, r1⟩ := h'
  refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), s * (t' i' * r * J) ^ k,
    mul_ne_zero s0 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hi' w575353) w847787)), ?_⟩
  rintro (j | j)
  · convert w249835.mul (s1 (.inl i')) (w249835.pow (r1 (.inr j)) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    ring
  · convert w249835.mul (s1 (.inr j)) (w249835.pow (r1 (.inl i')) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, mul_pow]
    field_simp

def w734571 (β : ℝ) (d : ℕ) (P : MvPolynomial κ ℂ) : Prop := P.IsHomogeneous d ∧ ∀ (b : ℝ) x, (∀ i, w134706 b (x i)) → w134706 (β + d * b) (eval x P)
variable {P P' : MvPolynomial κ ℂ}
theorem w734571.mono (h : w734571 β d P) (l : β ≤ β') : w734571 β' d P := by
  exact ⟨h.1, fun b x hx => w249835.mono (h.2 b x hx) (by linarith)⟩
theorem w734571.pow (h : w734571 β d P) (n : ℕ) : w734571 (n * β) (n * d) (P ^ n) := by
  refine ⟨mul_comm d n ▸ h.1.pow n, fun b x hx => ?_⟩
  rw [map_pow]
  exact w249835.mono (w249835.pow (h.2 b x hx) n) (le_of_eq (by push_cast; ring))
theorem w503213 [Fintype ι] {u : ι → MvPolynomial κ ℂ} (h : ∀ i, w734571 0 d (u i)) {c : ι → ℂ} (hc : ∀ i, w134706 β (c i))
    (l : Fintype.card ι ≤ Real.exp β') : w734571 (β' + β) d (∑ i, c i • u i) := by
  refine ⟨(homogeneousSubmodule κ ℂ d).sum_mem fun i _ => Submodule.smul_mem _ _ (h i).1, fun b x hx => ?_⟩
  simp only [map_sum, smul_eval]
  exact w249835.mono (w659326 _ (fun i _ => w249835.mul (hc i) ((h i).2 b x hx)) l) (le_of_eq (by ring))
variable [Fintype κ]
theorem w037665 [DecidableEq κ] (μ : w988684 κ d) : w734571 0 d (w097175 μ) := by
  refine ⟨w622490 μ, fun b x hx => ?_⟩
  rw [w097175, eval_monomial, one_mul, Finsupp.prod_pow]
  refine w249835.mono (w249835.v227210 _ _ (fun o => μ.1 o * b) fun o _ => w249835.pow (hx o) _) ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, w690937, zero_add]
theorem w292710 (h : P.IsHomogeneous d) (c : ∀ μ, w134706 β (P.coeff μ)) : w734571 (Fintype.card κ * d + β) d P := by
  classical
  obtain ⟨v, rfl⟩ := w372931 h
  refine w503213 w037665 (fun μ => ?_) ?_
  · convert c μ.1
    rw [G, coeff_sum, Finset.sum_eq_single μ (fun ν _ hν => ?_) (by simp)]
    · simp [w097175]
    · rw [w097175, coeff_smul, coeff_monomial, ite_eq_right fun e => hν (Subtype.ext e), smul_zero]
  · rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast w151875 κ d) (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) _)

theorem w553143 {Y : Set A} {z : A → κ → ℂ} {e Δ Q m ρ : ℕ} {B : ℝ} (h : w943200 Y 1 z e Δ Q B) (w858269 : 0 ≤ B) (w277002 : 0 ≤ β) (hQ : d' + d ≤ Q)
    {E : Fin m → MvPolynomial κ ℂ} (hE : ∀ j, w734571 β d (E j)) (hρ : (m + 1) * (Δ * (d' + 1) ^ e) ≤ ρ) :
    ∃ N ≤ ρ, ∃ R : Fin N → Fin m → MvPolynomial κ ℂ, (∀ t j, w734571 (ρ + ρ * (2 + (β + Q * B) + ρ)) d' (R t j)) ∧
      (∀ t i j, ∀ y ∈ Y, eval (z y) (R t i * E j - R t j * E i) = 0) ∧ ∀ R' : Fin m → MvPolynomial κ ℂ,
        (∀ j, (R' j).IsHomogeneous d') → (∀ i j, ∀ y ∈ Y, eval (z y) (R' i * E j - R' j * E i) = 0) →
          ∃ c : Fin N → ℂ, ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = ∑ t, c t * eval (z y) (R t j) := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.w715738
  choose! l w702372 l1 using s1
  obtain ⟨r, r1, I, ⟨J, w630743⟩, w367541⟩ := w147694 (fun (y : Y) (μ : w988684 κ d') => eval (z y) (w097175 μ)) (Δ * (d' + 1) ^ e) fun r J w513829 =>
    h.deg d' r (fun i => w097175 (J i)) (fun i => w622490 _) w513829
  choose w hw using w367541 J w630743
  let R : (Fin m × Fin r → ℂ) → Fin m → MvPolynomial κ ℂ := fun x j => ∑ a, x (j, a) • w097175 (J a)
  have w156232 : ∀ x j, (R x j).IsHomogeneous d' := fun x j =>
    (homogeneousSubmodule κ ℂ d').sum_mem fun i _ => Submodule.smul_mem _ _ (w622490 _)
  have re : ∀ x j p, eval p (R x j) = ∑ a, x (j, a) * eval p (w097175 (J a)) := fun x j p => by simp only [R, map_sum, smul_eval]
  have r2 : ∀ x i j, (R x i * E j - R x j * E i).IsHomogeneous (d' + d) := fun x i j =>
    ((w156232 x i).mul (hE j).1).sub ((w156232 x j).mul (hE i).1)
  let a : S × Fin m × Fin m → Fin m × Fin r → ℂ := fun p q =>
    (if q.1 = p.2.1 then eval (l p.1 • z p.1) (w097175 (J q.2)) * eval (l p.1 • z p.1) (E p.2.2) else 0) -
      if q.1 = p.2.2 then eval (l p.1 • z p.1) (w097175 (J q.2)) * eval (l p.1 • z p.1) (E p.2.1) else 0
  have a1 : ∀ p x, a p ⬝ᵥ x = l p.1 ^ (d' + d) * eval (z p.1) (R x p.2.1 * E p.2.2 - R x p.2.2 * E p.2.1) := fun p x => by
    rw [← w615984 (r2 x _ _), map_sub, map_mul, map_mul, re, re]
    simp only [a, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∀ (y : S) μ j (c : Prop) [Decidable c], w134706 (β + Q * B)
      (if c then eval (l y • z y) (w097175 (d := d') μ) * eval (l y • z y) (E j) else 0) := fun y μ j c _ => by
    have k : ∀ i, w134706 B ((l y • z y) i) := fun i => by simpa using l1 y y.2 i
    split_ifs
    · refine w249835.mono (w249835.mul ((w037665 μ).2 B _ k) ((hE j).2 B _ k)) ?_
      have : ((d' + d : ℕ) : ℝ) * B ≤ Q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) w858269
      push_cast at this
      linarith
    · exact w249835.v665726
  have c1 : Fintype.card (Fin m × Fin r) ≤ ρ := by
    simpa using (Nat.mul_le_mul m.le_succ r1).trans hρ
  have fr : ∀ V : Submodule ℂ (Fin m × Fin r → ℂ), Module.finrank ℂ V ≤ ρ := fun V =>
    (Submodule.finrank_le _).trans ((Module.finrank_fintype_fun_eq_card ℂ).le.trans c1)
  have sp := w249835.w579332 _ _ a _ ρ (by positivity) (fun p q => w742221 (a2 _ _ _ _) (a2 _ _ _ _)) (fr _)
  obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, w134706 (ρ * (2 + (β + Q * B) + ρ)) (v j)}
  refine ⟨_, fr _, fun t => R (v t), fun t j => w503213 (fun _ => w037665 _) (fun _ => (v1 t).2 _) (le_trans ?_ (ex _)),
    fun t i j => s2 _ hQ _ (r2 _ i j) fun y hy => ?_, fun R' h1 h2 => ?_⟩
  · rw [Fintype.card_fin]
    exact Nat.cast_le.2 (r1.trans ((Nat.le_mul_of_pos_left _ m.succ_pos).trans hρ))
  · exact (mul_eq_zero.1 ((a1 (⟨y, hy⟩, i, j) _).symm.trans ((v1 t).1 _))).resolve_left (pow_ne_zero _ (w702372 y hy))
  · choose u hu using fun j => w372931 (h1 j)
    let x : Fin m × Fin r → ℂ := fun q => ∑ μ, u q.1 μ * w μ q.2
    have x1 : ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = eval (z y) (R x j) := fun j y hy => by
      rw [← hu, w416948, re]
      simp only [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      beta_reduce
      rw [hw μ ⟨y, hy⟩, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (v2.ge (sp x fun p => by
      have := h2 p.2.1 p.2.2 _ (sY p.1.2)
      rw [a1]
      simp only [map_sub, map_mul, x1 _ _ (sY p.1.2)] at this ⊢
      rw [this, mul_zero]))
    refine ⟨c, fun j y hy => ?_⟩
    rw [x1 j y hy, ← hc]
    simp only [re, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end w581521.w926680.w794653
