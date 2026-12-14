import P.M01233
import P.M46496
import P.M38877

namespace w595962.w325710

open w807688 w242173.K NumberField Module Finset w342339 v531393 w217432.w711555

variable {n : ℕ} {K : w870640} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (w363232 n)}

omit [NumberField K] in
theorem w414965 (int : IsIntegral ℤ (v994059 β δ)) : ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem w539878 (int : IsIntegral ℤ (v994059 β δ)) {g m : ℕ} {c : w838412 g k m} (v : c.v225906 K ν) (nine : 9 ∣ k)
    {A : w589644 K} (d : c.w012522 A) : c.w085875 K (2 * v994059 β δ) ∧ c.w367364 K (3 * v994059 β δ) ↔
      ∀ (w : w793557 K) (E : v200799 w), ‖E.e (v994059 β δ)‖ = 1 → w966096 A w := by
  obtain ⟨x, hx⟩ := w414965 int
  rw [v994059, ← hx]
  exact (and_congr (v.w921658 d x) (v.w644295 nine (fun B _ _ => w888338 B) d x)).trans (w253231 x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem w662437 : (discr K).natAbs ≤ w175247 T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, w425541 table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) := Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a) (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ => (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (w628020 table hM σ i) (w628020 table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem w158024 : ∀ z ∈ K, w992508 (w175247 T δ b) z :=
  (w788670 K _).2 fun _ _ lt q => lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (w662437 table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (v994059 β δ))
include δ₀ int

theorem w454943 (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (hp : w175247 T δ b < p) :
    ‖ι (v994059 β δ)‖ = 1 ∧ ‖ι (2 * v994059 β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := w414965 int
  have x₀ : x ≠ 0 := fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [w175247, w208647 table, ← Algebra.norm_eq_matrix_det, ← hx, ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (w623558.1 o)).not_gt lt
  have one : ‖ι (v994059 β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K w340002) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [v994059, ← hx]
    exact le_antisymm (w265827 (ι.comp (algebraMap K w340002)) x) (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (w265827 _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by omega))⟩

omit table δ₀ in
theorem w930167 (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : w838412 g k m, c.v225906 K ν ∧
    c.w085875 K (2 * v994059 β δ) ∧ c.w367364 K (3 * v994059 β δ) ∧
      ∀ A : w589644 K, c.w012522 A → w807485 (x.v377247 β) A) :
    ∀ x ∈ out, ∃ A : w589644 K, w085875 b (v994059 β δ) A ∧ w807485 (x.v377247 β) A := fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, w634773⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.w539331
  ⟨A, ⟨dim.trans_le hg, (w539878 int valid nine d).1 ⟨two, three⟩⟩, w634773 A d⟩

theorem w818266 {S : ℕ} (bound : v992012 (b + n) (w175247 T δ b) S)
    (hk : (w657636 (b + n) S).factorial = k)
    (hH : w966917 (b + n) (w175247 T δ b) S + 2 * w019135 b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : w838412 g k m), c.v225906 K (w175247 T δ b) → c.w085875 K (2 * v994059 β δ) →
      c.w367364 K (3 * v994059 β δ) → c.v721114 H → 2 * w019135 g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : w589644 K, c.w012522 A → w807485 (x.v377247 β) A)
    (A : w589644 K) (good : w085875 b (v994059 β δ) A) : ∃ x ∈ out, w807485 (x.v377247 β) A := by
  have := bound.w159529 K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, w175247]
    omega) (w662437 table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (w454943 table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (w539878 int valid (hk ▸ w892730 _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le, q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (w860312 (mul_ne_zero (by decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

theorem w143511 (E b : ℕ) : ∃ out ∈ w478641 T E δ b,
    (∀ x ∈ out, ∃ A : w589644 K, w085875 b (v994059 β δ) A ∧ w807485 (x.v377247 β) A) ∧
      (v992012 (b + n) (w175247 T δ b) (w385343 (b + n) (w175247 T δ b) E) →
        ∀ A : w589644 K, w085875 b (v994059 β δ) A → ∃ x ∈ out, w807485 (x.v377247 β) A) := by
  unfold w478641
  generalize w385343 (b + n) (w175247 T δ b) E = S
  exact (w067177 table δ₀ int (Nat.factorial_ne_zero _) (w892730 _ S)
    (w158024 table) (fun p _ ι l => (w454943 table δ₀ int p ι l).2) b _).imp fun _ q =>
      ⟨q.1, w930167 int (w892730 _ S) q.2.1,
        fun bound => w818266 table δ₀ int bound rfl rfl q.2.2⟩

omit table δ₀ int in
theorem w578490 : w691063 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (w143511 table δ₀ int _ b).imp fun _ q => ⟨q.1, q.2.1, q.2.2 (w124117 e C h _ _ _ le_rfl)⟩

end w595962.w325710
