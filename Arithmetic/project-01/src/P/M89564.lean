module
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w364882

section w784899
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev w373479 : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem w636990 {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem w365050 {x : L} :
    x ∈ w008211 O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ w373479 O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := w636990 O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem w628011 {x y : L} (hy : y ∈ O) (hx : x ∈ w008211 O D) : y * x ∈ w008211 O D := by
  obtain ⟨hx, hI⟩ := (w365050 O D).1 hx
  exact (w365050 O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem w840770 {x y : L} (hx : x ∈ w008211 O D) (hy : y ∈ w008211 O D) :
    x + y ∈ w008211 O D := by
  obtain ⟨hx, hxI⟩ := (w365050 O D).1 hx
  obtain ⟨hy, hyI⟩ := (w365050 O D).1 hy
  exact (w365050 O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem w549485 : algebraMap (MvPolynomial τ ℚ) L D ∈ w008211 O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def w618822 : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := w036980 (w008211 O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact w840770 O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using w628011 O D O.zero_mem hx
  algebraMap_mem' a x hx := w628011 O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem w394954 : (w618822 O D : Set L) = w036980 (w008211 O D) := rfl

omit [Fintype τ] in
theorem w448001 : O ≤ w618822 O D := fun _ hy _ hx => w628011 O D hy hx

theorem w588862 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (w618822 O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (w549485 O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem w634509 (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    w373479 O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem w170390 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : w534333 O.toSubmodule) : w534333 (w618822 O D).toSubmodule := by
  obtain ⟨N, hN⟩ := w634509 O D hfg
  have w462571 : ∀ x ∈ w008211 O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (w365050 O D).1 hx
    exact w636990 O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have w490566 : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, w133564⟩ := w462571 _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at w133564
    rw [Algebra.smul_def, mul_left_comm, w133564, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨w490566, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem w166103 (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : w618822 O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := w634509 O D hfg
  have w108796 : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ w373479 O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ w373479 O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨w759742, w187398⟩ := (w365050 O D).1 hj
    have w931535 : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, w759742⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx w187398)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨w931535, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (w108796 _ x.2)).pow _).mul ((w108796 c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ w373479 O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := w636990 O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (w108796 c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ w373479 O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end w784899

theorem w959963 : w582619 := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨w618822 O D, w394954 O D, w448001 O D, w588862 O D hfg hD',
    w170390 O D hfg hD', fun hle => w166103 O D hfg hint hle⟩

end w439130.w364882
