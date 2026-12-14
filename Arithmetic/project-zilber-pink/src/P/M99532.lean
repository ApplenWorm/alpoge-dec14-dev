import P.M58264
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def w499190 (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • w684624 fun i => (c i : ℕ)
def w455360 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (w499190 N c) Θ y
structure w930055 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, w492462 y → w455360 Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', w492462 y → w492462 y' → w478944 (w455360 Ω Θ (2 * N) y) (w455360 Ω Θ (2 * N) y') →
    ∃ v ∈ w091238 ι, y' = y + (2 * N : ℂ) • v
  w373349 : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, w492462 y → MvPolynomial.eval (w455360 Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, w492462 y ∧ w478944 (w455360 Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem w722191 {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • w499190 N c ∈ w091238 ι := by
  rw [w499190, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact w854902 _
omit [Fintype ι] [DecidableEq ι] in
theorem w241127 {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ w091238 ι) : ∃ c m, x = w499190 N c + w684624 m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [w499190, w252276, e i, h1, mul_add]
theorem w930055.v164908 (F : w930055 Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : w492462 y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ w091238 ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, w449390 (Dvd.intro _ rfl) (w722191 two_pos c), hc⟩
theorem w626170 {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, w932335 fun y => f y c) (P : MvPolynomial κ' ℂ) :
    w932335 fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w090922 a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem w571149 {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem w760788 {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem w492462.add {x y : ι → ℂ} (hx : w492462 x) (hy : w492462 y) : w492462 (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem w492462.v121055 {x y : ι → ℂ} (hx : w492462 x) (hy : w492462 y) : w492462 (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem w492462.v964276 {x : ι → ℂ} (hx : w492462 x) (n : ℕ) : w492462 ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def w437290 (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem w734455 (Ω : Matrix ι ι ℤ) : (w437290 ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * w437290 ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [w437290, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem w307789 (a b c d : Matrix ι ι ℤ) : w093127 (fromBlocks a b c d) = fromBlocks (w093127 a) (w093127 b) (w093127 c) (w093127 d) := by
  ext (i | i) (j | j) <;> rfl
theorem w791392 (J : Matrix ι ι ℝ) : w093127 (w437290 ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * w093127 (w437290 ι) := by
  simp [w437290, w307789, fromBlocks_multiply]
theorem w995442 (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * w437290 ι =
    w437290 ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [w437290, fromBlocks_multiply]
theorem w508441 (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • w871141 (w437290 ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [w437290, w571166, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def w098041 {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def v779951 {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem w965536 {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : w508730 Ω σ Θ w223361 u N y y' c) (h' : w508730 Ω σ Θ w223361 u N q q' d) :
    w508730 (fromBlocks Ω 0 0 Ω) σ (w098041 Θ) (w098041 w223361) (v779951 u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.v227210 h'
theorem w422545 {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : w508730 (fromBlocks Ω 0 0 Ω) σ (w098041 Θ) (w098041 w223361) (v779951 u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ w091238 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ w091238 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, w508730 Ω σ Θ w223361 u N p p' a ∧ w508730 Ω σ Θ w223361 u N q q' b ∧ a * b = c := w568930 h h1 h2
theorem w930055.w824712 (F : w930055 Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : w492462 p) (hq : w492462 q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ w091238 (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (w098041 Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.v164908 N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.v164908 N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (w621556 Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure w428393 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, w194980 Ω χ J Θ
  D' : ∃ χ J, w194980 Ω χ J w223361
  h : w568688 Ω σ Θ w223361 u
  v : Val σ Θ w223361 u κ
  F : w930055 Ω Θ
  F' : w930055 Ω w223361
namespace w428393
variable (S : w428393 Ω σ Θ w223361 u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem w726354 {y : ι → ℂ} (hy : w492462 y) : ∃ y' c, w492462 y' ∧ w508730 Ω σ Θ w223361 u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.v308409 D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have w585824 : w217210 (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := w545402.2 (by simpa using (hw _ hK).2)
  have w413722 : w217210 (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := w545402.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, w276576 t → ∃ t' a, w492462 t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ w091238 ι →
      σ (L Ω (w871141 W *ᵥ z) Θ t) = a * L Ω z w223361 t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).v159054 h D.form h1 (w449390 (Dvd.intro _ rfl) ht)).v375454 h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (w276576.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).v153280, fun z hz => (p _ (w866382 W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.w242935 w585824 dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ w091238 ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (w871141 W *ᵥ w499190 (2 * N) c) Θ ∧
      L Ω (w871141 (u (2 * (2 * N) ^ 2)) *ᵥ x) w223361 = σ ρ • L Ω (w499190 (2 * N) c) w223361 := fun x hx => by
    have hz := w866382 (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := w241127 hM hz
    have e1 := D.w242935 w413722 dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.w775631 (w871141 W *ᵥ w499190 (2 * N) c) (W *ᵥ m)
    have w694113 := D'.w775631 (w499190 (2 * N) c) m
    rw [← w313727, ← mulVec_add] at e2
    rw [← e] at e2 w694113
    refine ⟨c, _, e2, w694113.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, w276576 t ∧ L Ω (w871141 W *ᵥ w499190 (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact w570471 _ D.ne (funext ((w993605 D.form D.w499379 _).1.v867707 (w090922 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, w694113, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (w722191 hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.w373349 N hN (fun c => σ (L Ω (w871141 W *ᵥ w499190 (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.v164908 N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← w571149, map_eq_zero]
    refine (w626170 (fun c => (w993605 D.form D.w499379 _).1) _).v867707 (w090922 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, w571149]
    simp only [r _ (w722191 hM _)]
    exact (w760788 hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem v584265 {y p q : ι → ℂ} {a b : ℂ} (hy : w492462 y) (hp : w492462 p) (hq : w492462 q) (h1 : w508730 Ω σ Θ w223361 u (2 * N) y p a)
    (h2 : w508730 Ω σ Θ w223361 u (2 * N) y q b) : ∃ v ∈ w091238 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * v407895 Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.v308409 D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have w585824 : w217210 (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    w545402.2 (by simpa using (hw _ hK).2)
  have w277002 := (h2.const h2 (F.v164908 N hy)).1
  obtain ⟨v, w573381, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.v164908 N hy)).1 w277002, funext fun c => by
    have hz := w722191 (by omega) c
    have := (h1 _ (w866382 (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (w866382 _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.w242935 w585824 dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff w277002, mul_comm]; exact this.symm⟩
  exact ⟨v, w573381, rfl, (h2.const (h1.shift D' w573381) (F.v164908 N hy)).2⟩
omit hN in
theorem w248185 : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → w492462 p → w492462 q →
    w508730 Ω σ Θ w223361 u (2 * N * N₀) p p' a → w508730 Ω σ Θ w223361 u (2 * N * N₀) q q' b → ∃ c d,
      w508730 Ω σ Θ w223361 u (2 * N) (p + q) (p' + q') c ∧ w508730 Ω σ Θ w223361 u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : w568688 _ σ (w098041 Θ) (w098041 w223361) (v779951 u) := h.v227210
  have h4 : w568688 _ σ (w098041 (w098041 Θ)) (w098041 (w098041 w223361)) (v779951 (v779951 u)) := h2.v227210
  have D2 : w194980 _ _ _ (w098041 Θ) := D.v227210
  have w384949 : w194980 _ _ _ (w098041 (w098041 Θ)) := D2.v227210
  have E2 : w194980 _ _ _ (w098041 w223361) := D'.v227210
  have w608183 : w194980 _ _ _ (w098041 (w098041 w223361)) := E2.v227210
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := w435907 w384949 w384949 w608183 w608183 h4 h4 hk hk two_pos
    (w734455 Ω) (w791392 J) (w734455 Ω) fun N _ => w545402.2 (congrArg _ (w995442 (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (w965536 (w965536 s1 s2) (w965536 s1 s2))
  have w575353 : w492462 (0 : ι → ℂ) := fun _ => rfl
  rw [w508441, w508441, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, w823203⟩ := w422545 H1 (F.w824712 N (hp.add hq) (hp.v121055 hq)) (F.w824712 N w575353 w575353)
  have w673434 := (t2.const (w965536 (v.pm hM) (v.pm hM)) (F.w824712 N w575353 w575353)).2
  obtain ⟨c, d, w748634, w874698, w105799⟩ := w422545 t1 (F.v164908 N (hp.add hq)) (F.v164908 N (hp.v121055 hq))
  exact ⟨c, d, w748634, w874698, by rw [w105799, ← w673434, w823203]⟩
theorem v477196 {p q p' q' : ι → ℂ} {a b : ℂ} (hp : w492462 p) (hq : w492462 q) (hp' : w492462 p') (hq' : w492462 q')
    (h1 : w508730 Ω σ Θ w223361 u (2 * N) p p' a) (h2 : w508730 Ω σ Θ w223361 u (2 * N) q q' b) : ∃ c d,
      w508730 Ω σ Θ w223361 u (2 * N) (p + q) (p' + q') c ∧ w508730 Ω σ Θ w223361 u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.w248185
  have w860464 : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.w726354 w860464 hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.w726354 w860464 hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.v584265 hN hp r1 hp' (s1.v375454 S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.v584265 hN hq r2 hq' (s2.v375454 S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, w748634, w874698, w823203⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have w673434 := w748634.shift D' (add_mem hl hm)
  have w105799 := w874698.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at w673434
  rw [smul_sub, ← add_sub_add_comm] at w105799
  refine ⟨_, _, w673434, w105799, ?_⟩
  have : ex (-(N * v407895 Ω (l + m) (p₁ + q₁))) * ex (-(N * v407895 Ω (l - m) (p₁ - q₁))) =
      ex (-(N * v407895 Ω l p₁)) ^ 2 * ex (-(N * v407895 Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← w958366, v407895, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * v407895 Ω l p₁)) ^ 2 * ex (-(N * v407895 Ω m q₁)) ^ 2 * w823203
def v453658 : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | w492462 p.1 ∧ w492462 p.2 ∧ ∃ c, w508730 Ω σ Θ w223361 u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.v477196 hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.v477196 hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem v863220 {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.v453658 hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.v453658 hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.w726354 hK (a.v964276 n)
  obtain ⟨-, r', d', s'⟩ := (S.v453658 hK).nsmul_mem (x := (_, w)) ⟨a.v964276 n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, w573381, e1, -⟩ := S.v584265 hK a r' b s' h
  refine ⟨a.v964276 n, b.v964276 n, d * ex (-(N * v407895 Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.v375454 S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (w841239 e w573381) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end w428393

theorem w316673 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (w684624 x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, w287139]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, w958366]
  | single i n =>
    have : w684624 (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, w252276, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, w287139]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← w958366]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (w714227 (a i)) ?_
      rw [← w958366, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem w098123 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (w684624 x ⬝ᵥ a *ᵥ w684624 x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have w603763 : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, w603763 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have w553964 : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, w603763 (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine w316673 (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (w316673 (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [w603763 (Pi.single i 1), pb]) (fun j => w553964 _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end w810138.w994896
