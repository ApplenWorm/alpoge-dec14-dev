module
public import P.M76093

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K]

private def w061197 (i : ι) : v973332 fun _ : ι => 2 := ⟨(i, 0), Nat.two_pos⟩

private theorem w703553 : Function.Injective (w061197 (ι := ι)) := fun i j h => by
  simpa [w061197] using congrArg (fun v : v973332 fun _ : ι => 2 => v.1.1) h

variable (K) in
private def w711312 {σ : Type} (f : σ → ι) : MvPolynomial σ ℤ →+* v129527 K fun _ : ι => 2 :=
  (aeval fun s => (X (w061197 (f s)) : v129527 K fun _ : ι => 2)).toRingHom

private theorem w618770 (i : ι) (k : ℕ) :
    v957260 p 1 (Finsupp.single (w061197 i) k) = k / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single]
  simp only [w269440, w061197, Pi.one_apply, one_mul, nsmul_eq_mul, zero_add, pow_one]
  field_simp

private theorem w772912 {σ : Type} (f : σ → ι) (n : σ →₀ ℕ) :
    v957260 p 1 (n.mapDomain fun s => w061197 (f s)) = n.degree / p := by
  induction n using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add n n' hn hn' => rw [Finsupp.mapDomain_add, w763942, hn, hn', map_add]; push_cast; ring
  | single s k => rw [Finsupp.mapDomain_single, w618770, Finsupp.degree_single]

omit [Fact p.Prime] in
private theorem w364966 {σ : Type} (f : σ → ι) (c : MvPolynomial σ ℤ) :
    w711312 K f c = rename (fun s => w061197 (f s)) (map (Int.castRingHom K) c) := by
  induction c using MvPolynomial.induction_on with
  | C n => simp [w711312]
  | add c c' hc hc' => rw [map_add, hc, hc', map_add, map_add]
  | mul_X c s hc => rw [map_mul, map_mul, map_mul, hc]; simp [w711312]

private theorem w444365 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (c : MvPolynomial σ ℤ) : w711312 K f c ∈ w271546 p _ K 1 (c.totalDegree / p) := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [w364966, support_rename_of_injective (f := fun s => w061197 (f s))
    (w703553.comp hf)] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
  rw [w772912]
  gcongr
  exact_mod_cast le_totalDegree (support_map_subset _ _ hn)

private theorem w654003 (f : MvPolynomial ι ℤ) :
    (w418905 p K f).coeff 0 = w711312 K id f := by
  have h := DFunLike.congr_fun
    (comp_aeval (R := ℤ) (w317477 p (fun _ : ι => 2) K)
      (WittVector.constantCoeff (p := p)).toIntAlgHom) f
  refine (WittVector.constantCoeff_apply _).symm.trans (h.trans ?_)
  simp [w711312, w317477, w061197, WittVector.constantCoeff_apply]
  rfl

private theorem w819014 (𝒟 : v810778 ι) (l : {l // l ∉ 𝒟.T}) :
    (w418905 p K (𝒟.rel l)).coeff 0 =
      (𝒟.ν l).eval₂ (w711312 K Subtype.val) (X (w061197 l.1)) := by
  rw [w654003, v810778.rel, w157710, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (fun n => by simp [w711312]) fun i => by simp [w711312]
  · simp [w711312]

private theorem w740627 [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (g : ℕ) :
    w899055 p K 𝒟.lead ^ g = ∏ l, w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) := by
  rw [w899055, w654003, v810778.lead, map_prod, ← pow_mul, ← Finset.prod_pow,
    mul_comm p g]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [w711312, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rfl

private theorem w049176 {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (u : ι) (m : v174850 fun _ : ι => 2) (ν : Polynomial (MvPolynomial σ ℤ)) :
    monomial m (1 : K) * ν.eval₂ (w711312 K f) (X (w061197 u)) ∈ restrictSupport K
      {a | ∃ i, ∃ n ∈ (ν.coeff i).support,
        a = m + n.mapDomain (fun s => w061197 (f s)) + Finsupp.single (w061197 u) i} := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_restrictSupport_iff]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
  rw [w364966, support_rename_of_injective (f := fun s => w061197 (f s))
    (w703553.comp hf)] at hc₁
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc₁
  rw [X_pow_eq_monomial] at hc₂
  rw [Finset.mem_singleton.1 (support_monomial_subset hb),
    Finset.mem_singleton.1 (support_monomial_subset hc₂)]
  exact ⟨i, n, support_map_subset _ _ hn, by rw [add_assoc]⟩

private theorem w061073 {σ : Type} (f : σ → ι) (u : ι) (m : v174850 fun _ : ι => 2)
    (n : σ →₀ ℕ) (i : ℕ) {D : ℝ} {b : ℕ} (hm : v957260 p 1 m ≤ D) (hn : n.degree + i ≤ b * p) :
    v957260 p 1 (m.erase (w061197 u) + n.mapDomain (fun s => w061197 (f s)) +
      Finsupp.single (w061197 u) i) ≤ D + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hsplit := congrArg (v957260 p 1) (Finsupp.single_add_erase (w061197 u) m)
  rw [w763942, w618770] at hsplit
  have hk : (0 : ℝ) ≤ m (w061197 u) / p := by positivity
  have hn' : ((n.degree : ℝ) + i) / p ≤ b := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hn
  rw [w763942, w763942, w772912, w618770, add_assoc, ← add_div]
  linarith

private def replace {σ : Type} (f : σ → ι) (u : ι) (B : v129527 K fun _ : ι => 2)
    (P : ℕ → Polynomial (MvPolynomial σ ℤ)) : v129527 K fun _ : ι => 2 :=
  ∑ m ∈ B.support, B.coeff m • (monomial (m.erase (w061197 u)) (1 : K) *
    (P (m (w061197 u))).eval₂ (w711312 K f) (X (w061197 u)))

private theorem w808185 {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    (B : v129527 K fun _ : ι => 2) (P : ℕ → Polynomial (MvPolynomial σ ℤ)) :
    replace f u B P ∈ restrictSupport K {a | ∃ m ∈ B.support, ∃ i,
      ∃ n ∈ ((P (m (w061197 u))).coeff i).support, a = m.erase (w061197 u) +
        n.mapDomain (fun s => w061197 (f s)) + Finsupp.single (w061197 u) i} :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (restrictSupport_mono K
    (by rintro _ ⟨i, n, hn, ha⟩; exact ⟨m, hm, i, n, hn, ha⟩) (w049176 hf u _ _))

private theorem w776814 {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    {B : v129527 K fun _ : ι => 2} {P : ℕ → Polynomial (MvPolynomial σ ℤ)} {D : ℝ} {b : ℕ}
    (hB : B ∈ w271546 p _ K 1 D) (hP : ∀ m ∈ B.support, ∀ i,
      ∀ n ∈ ((P (m (w061197 u))).coeff i).support, n.degree + i ≤ b * p) :
    replace f u B P ∈ w271546 p _ K 1 (D + b) := by
  refine w606670.2 fun a ha => ?_
  obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (w808185 hf u B P) ha
  exact w061073 f u m n i (w606670.1 hB m hm) (hP m hm i n hn)

private theorem w579604 {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => 2) K 1 γ ≤ w271546 p _ K 1 γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w057133 {H : Submodule K (v129527 K fun _ : ι => 2)} {γ γ' : ℝ} (h : γ ≤ γ') :
    H * w271546 p _ K 1 γ ≤ H * w271546 p _ K 1 γ' :=
  mul_le_mul' le_rfl (w579604 h)

private theorem w413573 {H : Submodule K (v129527 K fun _ : ι => 2)} {x y : v129527 K fun _ : ι => 2}
    {γ γ' : ℝ} (hx : x ∈ H * w271546 p _ K 1 γ) (hy : y ∈ w271546 p _ K 1 γ') :
    x * y ∈ H * w271546 p _ K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun h hh d hd => ?_) fun u u' hu hu' => ?_
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hh (w294710 hd hy)
  · rw [add_mul]
    exact add_mem hu hu'

private theorem w546199 (w462571 : w883086) {σ : Type} {f : σ → ι}
    (hf : Function.Injective f) (u : ι) (hu : ∀ s, f s ≠ u) {g : ℕ}
    {ν : Polynomial (MvPolynomial σ ℤ)} (hν : w596923 g ν) (hN : 0 < ν.natDegree) {D : ℝ}
    {B : v129527 K fun _ : ι => 2} (hB : B ∈ w271546 p _ K 1 D)
    (he : ∀ m ∈ B.support, m (w061197 u) ≤ g * p) :
    ∃ Q R : v129527 K fun _ : ι => 2, w711312 K f ν.leadingCoeff ^ (g * p) * B =
      Q * ν.eval₂ (w711312 K f) (X (w061197 u)) + R ∧ Q ∈ w271546 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧
      R ∈ w271546 p _ K 1 (D + (g * (g + 2) : ℕ)) ∧ ∀ a ∈ R.support, a (w061197 u) < ν.natDegree ∧
        ∃ m ∈ B.support, ∀ w, w ≠ u → (∀ s, f s ≠ w) → a (w061197 w) = m (w061197 w) := by
  classical
  have w157548 : ∀ j, ∃ q r : Polynomial (MvPolynomial σ ℤ), j ≤ g * p →
      Polynomial.C ν.leadingCoeff ^ (g * p) * Polynomial.X ^ j = q * ν + r ∧
        r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
        ∀ k, v992012 (g * p * (g + 1)) (q.coeff k) ∧ v992012 (g * p * (g + 1)) (r.coeff k) := by
    intro j
    by_cases hj : j ≤ g * p
    · obtain ⟨q, r, h₁, h₂, h₃, h₄, -⟩ := w462571 σ g (g * p) j ν hν hN hj
      exact ⟨q, r, fun _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose q r hqr using w157548
  have hgp : g ≤ g * p := Nat.le_mul_of_pos_right g (Fact.out : p.Prime).pos
  have hsize : g * p * (g + 1) + g * p = g * (g + 2) * p := by ring
  have w713276 : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      i ≤ P.natDegree := fun P i n hn =>
    Polynomial.le_natDegree_of_ne_zero fun h0 => by simp [h0] at hn
  have w639332 : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      v992012 (g * p * (g + 1)) (P.coeff i) → n.degree ≤ g * p * (g + 1) := fun P i n hn hb =>
    (le_totalDegree hn).trans hb.1
  refine ⟨replace f u B q, replace f u B r, ?_, w776814 hf u hB fun m hm i n hn => ?_,
    w776814 hf u hB fun m hm i n hn => ?_, fun a ha => ?_⟩
  · conv_lhs => rw [as_sum B]
    rw [replace, replace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : monomial m (B.coeff m) = C (B.coeff m) * monomial
        (m.erase (w061197 u) + Finsupp.single (w061197 u) (m (w061197 u))) 1 := by
      rw [C_mul_monomial, mul_one, add_comm, Finsupp.single_add_erase]
    have key := congrArg (Polynomial.eval₂ (w711312 K f) (X (w061197 u))) (hqr _ (he m hm)).1
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at key
    rw [hm', monomial_add_single, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination (C (B.coeff m) * monomial (m.erase (w061197 u)) (1 : K)) * key
  · have h₁ := w639332 _ i n hn ((hqr _ (he m hm)).2.2.2 i).1
    have h₂ := (w713276 _ i n hn).trans (hqr _ (he m hm)).2.2.1
    linarith [he m hm]
  · have h₁ := w639332 _ i n hn ((hqr _ (he m hm)).2.2.2 i).2
    have h₂ := (w713276 _ i n hn).trans_lt (hqr _ (he m hm)).2.1
    linarith [hν.1]
  · obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (w808185 hf u B r) ha
    have hrange : ∀ w, (∀ s, f s ≠ w) → w061197 w ∉ Set.range fun s => w061197 (f s) :=
      fun w hw ⟨s, hs⟩ => hw s (w703553 hs)
    refine ⟨?_, m, hm, fun w hw hwf => ?_⟩
    · have hi := (w713276 _ i n hn).trans_lt (hqr _ (he m hm)).2.1
      simpa [Finsupp.mapDomain_of_notMem_range _ _ (hrange u hu)] using hi
    · have hvw : w061197 u ≠ w061197 w := fun h => hw (w703553 h).symm
      simp [Finsupp.erase_ne hvw.symm, Finsupp.mapDomain_of_notMem_range _ _ (hrange w hwf), hvw]

private theorem w453894 [Fintype ι] [DecidableEq ι] (w462571 : w883086) (𝒟 : v810778 ι)
    {g : ℕ} (w438711 : 𝒟.v686540 g) {A : v129527 K fun _ : ι => 2} (hA : A ∈ w271546 p _ K 1 g)
    (s : Finset {l // l ∉ 𝒟.T}) : ∃ r : v129527 K fun _ : ι => 2,
      r ∈ w271546 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) ∧
      (∀ a ∈ r.support, ∀ l, (l ∈ s → a (w061197 l.1) < (𝒟.ν l).natDegree) ∧
        (l ∉ s → a (w061197 l.1) ≤ g * p)) ∧
      (∏ l ∈ s, w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r ∈
        Submodule.span K (Set.range fun l => (w418905 p K (𝒟.rel l)).coeff 0) *
          w271546 p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, by simpa using hA, fun a ha l => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ?_⟩, by simp⟩
    have hsplit := congrArg (v957260 p 1) (Finsupp.single_add_erase (w061197 l.1) a)
    rw [w763942, w618770] at hsplit
    have h₀ := w073840 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one)
      (a.erase (w061197 l.1))
    have hle : (a (w061197 l.1) : ℝ) / p ≤ g := by linarith [w606670.1 hA a ha]
    rw [div_le_iff₀ hp] at hle
    exact_mod_cast hle
  | insert l s hl ih =>
    obtain ⟨r, hr, w354342, hmem⟩ := ih
    have hT : ∀ (w : {l // l ∉ 𝒟.T}) (t : 𝒟.T), (t : ι) ≠ w := fun w t h => w.2 (h ▸ t.2)
    obtain ⟨Q, R, hQR, hQ, hR, hRs⟩ := w546199 w462571 Subtype.val_injective l.1 (hT l)
      (w438711.bounded l) (w438711.pos l) hr fun m hm => (w354342 m hm l).2 hl
    have hbound : ((g + s.card * (g * (g + 2)) : ℕ) : ℝ) + (g * (g + 2) : ℕ) =
        (g + (insert l s).card * (g * (g + 2)) : ℕ) := by
      rw [Finset.card_insert_of_notMem hl]
      push_cast
      ring
    refine ⟨R, hbound ▸ hR, fun a ha l' => ?_, ?_⟩
    · obtain ⟨hlt, m, hm, hmw⟩ := hRs a ha
      by_cases h : l' = l
      · subst h
        exact ⟨fun _ => hlt, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
      · rw [hmw l'.1 (fun h' => h (Subtype.ext h')) (hT l'), Finset.mem_insert]
        simpa [h] using w354342 m hm l'
    · have hρ : (𝒟.ν l).eval₂ (w711312 K Subtype.val) (X (w061197 l.1)) ∈
          Submodule.span K (Set.range fun l => (w418905 p K (𝒟.rel l)).coeff 0) :=
        Submodule.subset_span ⟨l, w819014 𝒟 l⟩
      have hlc : w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) ∈
          w271546 p _ K 1 (g * (g + 2) : ℕ) := by
        refine w579604 ?_ (w539713 (w444365 Subtype.val_injective _) _)
        have hd : ((𝒟.ν l).leadingCoeff.totalDegree : ℝ) ≤ g :=
          by exact_mod_cast ((w438711.bounded l).2 _).1
        have hgp := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ g * p)
        rw [mul_div_assoc', div_le_iff₀ hp]
        push_cast
        nlinarith
      rw [Finset.prod_insert hl, ← hbound]
      rw [show w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) *
          (∏ l ∈ s, w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - R =
          ((∏ l ∈ s, w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r) *
            w711312 K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) +
          (𝒟.ν l).eval₂ (w711312 K Subtype.val) (X (w061197 l.1)) * Q by linear_combination hQR]
      exact add_mem (w413573 hmem hlc)
        (w057133 (by simp) (Submodule.mul_mem_mul hρ hQ))

private theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * (g * (g + 2)) ≤ G' g := by
  have w547274 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.1.2 b)
  have w453135 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (w547274 b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  have w462571 : g + g * (g * (g + 2)) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · calc g + g * (g * (g + 2)) ≤ (g + 2) ^ 3 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g + g * (g * (g + 2)) ≤ G g := w462571.trans (hG.1.2 g)
    _ ≤ G^[98] (G g) := w453135 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem w751550 : w788409 := by
  classical
  intro _ w462571 G G' hG _ ι _ _ 𝒟 g w438711 p _ K _ _ A hA
  obtain ⟨r, hr, w354342, hmem⟩ := w453894 w462571 𝒟 w438711 hA Finset.univ
  refine ⟨r, fun l => (degreeOf_lt_iff (w438711.pos l)).2 fun a ha =>
    (w354342 a ha l).1 (Finset.mem_univ _), ?_⟩
  rw [w740627]
  refine w057133 ?_ hmem
  have hcard : (Finset.univ : Finset {l // l ∉ 𝒟.T}).card ≤ g :=
    (Fintype.card_subtype_le _).trans w438711.card_le
  have := (Nat.add_le_add_left (Nat.mul_le_mul_right (g * (g + 2)) hcard) g).trans (w499395 hG g)
  exact_mod_cast this

end w439130.w250134.w618655
