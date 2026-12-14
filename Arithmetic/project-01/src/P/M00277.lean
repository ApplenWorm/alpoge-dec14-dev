import P.M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w546555
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w955610 (v818239 v896959 w874281 Over)
open w901613.w885523 (w231743 w366016 w219229 v644959)
noncomputable section
variable {ι τ : Type}

theorem w278577 {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : w231743 k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem w067648 {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : w366016 k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem w361750 {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem w198500 {K : Type} [Field K] (s : Finset τ) (a : τ → Germ w769829 K) :
    ∀ᶠ n in w769829, w460362 (∑ i ∈ s, a i) n = ∑ i ∈ s, w460362 (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using w208315
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, w585212 (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem w934830 {K : Type} [Field K] (g : Matrix ι ι (Germ w769829 K)) (z : ι → Germ w769829 K) :
    ∀ᶠ n in w769829, v821038 n (g *ᵥ z) = g.map (w460362 · n) *ᵥ v821038 n z := by
  filter_upwards [eventually_all.2 fun i => w198500 Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => w256264 (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem w423306 {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ w769829 K)} (h : g.det ≠ 0) :
    ∀ᶠ n in w769829, (g.map (w460362 · n)).det ≠ 0 := by
  refine (w601926 (p := fun n x => x ≠ 0 → g.map (w460362 · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | w253539
  · exact (w208315 (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [w937067 fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, w253539, z⟩), w934830 g y] with n a b _ using b ▸ a
theorem w270510 {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, v644959 F (g *ᵥ y) = g *ᵥ v644959 G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have w456038 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have w475049 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, w456038]; simp only [aeval_X]
  rw [← w456038]
  exact _root_.funext fun i => (w475049 L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (w475049 k y _).symm.trans ((congrFun (h y) i).trans (congrFun (w456038 k y G) i).symm)))

theorem w039402 {D : ℕ → ℕ} {w : ℕ → ℝ} (p : v010796 D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ v229546 D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in w769829,
      e * v818239 (v821038 n z) ≤ v818239 (v821038 n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (w955610.w980487 (w460362 0 n))).trans_le (by simpa using w955610.w663510 _)⟩
  obtain ⟨M, q, w087246, w105579⟩ := E291425.v560693 G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := w739677 p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (w503849 p).1 (hρ _)
  have w358612 : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (w105579 l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at w358612 ⊢
  obtain ⟨l₀, w702372⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) w702372 (by simp [w358612, s])
  obtain ⟨B, hB⟩ := v081207.w634901 z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : w874281 O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : w874281 O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have w277002 : 0 < w874281 O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 w702372)).trans_le (w198960 O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos w277002 M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [w358612]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (w361750 O ρ (w087246 l i) (fun α s => w198960 O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => w198960 O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (w198960 O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, w937067 (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), w937067 u0,
    eventually_all.2 fun i : ι' × ι => w256264 (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := w129098 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg v818239 (_root_.funext r)).trans (w955610.w839882 x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ v818239 (v821038 n u) + _; linarith))

theorem w704127.top {δ n : ℕ} (d : w704127 δ n) {g : Matrix (Fin 3) (Fin 3) w687479} (h : g.det ≠ 0) : ∃ z u : Fin 3 → w687479,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < v818239 z ∧ v818239 u ≤ v818239 z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) w687479, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.w757149 ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, w630743, w367541⟩ := (Finset.range b).exists_max_image (fun j => v818239 ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at w630743 w367541
  have k : ∀ v : Fin 3 → w687479, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (w367541 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt w630743).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (w955610.w980487 0).trans_le (w955610.w663510 _)
    · exact (w955610.w148100 _ c0).trans_le (w367541 a lt)
  · exact w367541 _ s

theorem w138714 : w793860 := fun δ S f hf => by
  refine ⟨S.w423475, fun ⟨g, G, w586492, hG, w882648, e⟩ => ?_⟩
  haveI := w067648 S.w423475
  choose G₀ h₀ using fun i => w278577 (w882648 i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.v760515 Q) := ⟨_, rfl⟩
  have w331914 : γ.det ≠ 0 := fun s => w586492 ((algebraMap S.v760515 Q).injective
    (((algebraMap S.v760515 Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (w460362 · n))
  obtain ⟨Z, w512847⟩ := w020240 z
  obtain ⟨c, hc⟩ := w039402 S.w989948 ((algebraMap S.v760515 Q).comp S.v457408.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.v457408.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.w721993 (S.v457408.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := w270510 e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.v760515 Q).comp S.v457408.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.v760515 Q).comp S.v457408.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in w769829, False := by
    filter_upwards [hc, w512847, w423306 w331914, w934830 γ Z, w934830 γ W, hf.2, w399698 c, S.w989948,
      eventually_all.2 fun i => S.w819413 (γ *ᵥ Z) (f.F i)] with n w747348 w583709 w462446 w810668 w623347 w355749 w331617 w709898 w069654
    have w456038 : γ.map (w460362 · n) *ᵥ v821038 n W = γ.map (w460362 · n) *ᵥ u n := by
      rw [← w623347, ← k, a3 n w462446, ← w583709, ← w810668]
      exact _root_.funext fun i => (w069654 i).trans (by rw [w355749, eval_map]; rfl)
    rw [w583709, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 w462446.isUnit) w456038] at w747348
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 w709898.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have w579066 := zero_le_one.trans w709898.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (w955610.w663510 (z n))
    linarith [a1 n w462446, a2 n w462446]
  exact this.exists.elim fun _ => id

end
end w901613.w546555
