import P.M80623

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)

private lemma w010993 {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : v174850 fun _ : κ => n) :
    ∑ k, w731930 p I k = Finsupp.weight (fun v : v973332 fun _ : κ => n => p ^ v.1.2) I := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma w467248 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : v174850 fun _ : ζ => m + 1) :
    v957260 p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : v973332 fun _ : ζ => m + 1 => p ^ v.1.2) b : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma w068403 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : v174850 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : v973332 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma w819762 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (w573381 : ∀ l a, w130144 p K (m + 1) w (C : ℕ) (v l a)) (I : v174850 fun _ : κ => m + 1)
    (M : w007973 K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, w731930 p b (i, k) = w731930 p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ w714333 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m)) := by
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have w795580 : M ∈ w271546 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [w271546, mem_restrictSupport_iff]
    intro b hb
    have h1 := w467248 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : v973332 fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← w010993, ← w010993, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change v957260 p 1 b ≤ _
    rw [le_div_iff₀ w527694, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ w714333 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem w795580
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => w573381 q.1 q.2) hmem

private lemma w115614 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ w714333 p K n w a) (r : ℕ) : z ^ r ∈ w714333 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring


private lemma w745283 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : w130144 p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ w714333 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := w115614 hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem w518863 : w677243 := by
  intro hS hL hId w969528 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w w181343 hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, w573381, hu, -, hy⟩ := w181343
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have w527694 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w267003 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast w527694
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have w482259 : v = w611353 p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [w611353, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, w573381 l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨w878357, w356909, w064145⟩ := hL p m Γ K (Option ι) κ (by omega)
  have w040005 : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (w878357 J' I) ≠ 0 → index p m Γ J' ≤ index p m Γ I := by
    intro J' I h
    have w713276 : w878357 J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (w878357 J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (w356909 J' I b hb).2.2
    omega
  have w608649 : ∀ J J', (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := w969528 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : v174850 fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤ θ + 1 := by
    intro I hI
    have := w068403 (p := p) hΓ I
    rw [div_le_iff₀ w267003]
    have hle : Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I ≤ (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (w578634 p m x (w611353 p x u₁ e δ) Q).support,
      (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (w878357 J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [w482259, (w064145 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (w878357 J' I) = 0
    · simp [h2]
    · have hle := w040005 J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp w713276
      exact (w608649 _ _ h1).trans (w040005 _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (w878357 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := w040005 J' I h2
    obtain ⟨-, hP⟩ := w969528 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have w157548 : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [w157548, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have w106157 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', w204972, w704941⟩ := hu.2
    have w760437 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [w204972, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have w679466 : w130144 p K (m + 1) w (c : ℕ) u₁ := by rw [w760437]; exact w704941
    have hb := w745283 hS w679466 (δ * (θ + 1))
    have w055743 : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), w055743, one_pow, one_mul]
    have w046200 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb w106157
    rw [← hM₁] at w046200
    have w959506 := w819762 (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (w878357 J' I) fun b hb k => (w356909 J' I b hb).2.1 k
    have hua := w745283 hS hu.1 a
    have w264725 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ w046200 w959506)
    refine (hS p K (m + 1) η S w).1 ?_ w264725
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have w083233 : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have w367382 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have w673740 : (c : ℝ) * (((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have w555264 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast w083233
    push_cast at w555264 w673740 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (w878357 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := w040005 J' I h2
    obtain ⟨-, hP⟩ := w969528 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have w157548 : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt w267003)
    rw [w157548] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : w130144 p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have w887421 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have w582939 := w819762 (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (w878357 J' I)
      fun b hb k => (w356909 J' I b hb).2.1 k
    have w264725 := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ w887421 w582939
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ w264725
    have hW := hWr I hI
    have w083233 : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have w555264 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast w083233
    push_cast at w555264 ⊢
    linarith

end w439130.w078010
