module
public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open MvPolynomial

private theorem w899999 {σ : Type*} (q : MvPolynomial σ ℚ) :
    ∃ (q₁ : MvPolynomial σ ℤ) (m : ℤ), m ≠ 0 ∧
      q₁.map (Int.castRingHom ℚ) = C (m : ℚ) * q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.num, a.den, by exact_mod_cast a.den_ne_zero, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    obtain ⟨q₁, k, hk, hq₁⟩ := hq
    refine ⟨C k * p₁ + C m * q₁, m * k, mul_ne_zero hm hk, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp₁, hq₁, Int.cast_mul, C_mul]
    simp only [eq_intCast]
    ring
  | mul_X p i hp =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    exact ⟨p₁ * X i, m, hm, by rw [map_mul, map_X, hp₁, mul_assoc]⟩

private theorem w742769 {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p.map (Int.castRingHom ℚ)).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]

private theorem w817149 {N : ℕ} {p : MvPolynomial (Fin N) ℤ}
    (hp : 0 < p.totalDegree) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ p := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨f, hprime, w812489⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  by_contra hno
  push Not at hno
  have w795580 : ∀ π ∈ f, π.totalDegree = 0 := fun π hπ => by
    by_contra h
    exact hno π (hprime π hπ) (Nat.pos_of_ne_zero h) ((Multiset.dvd_prod hπ).trans w812489.dvd)
  have w728137 : f.prod.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_multiset_prod f).trans (le_of_eq ?_))
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hd
    exact w795580 π hπ
  obtain ⟨u, hu⟩ := w812489
  have hu0 : (u : MvPolynomial (Fin N) ℤ).totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have := totalDegree_mul f.prod (u : MvPolynomial (Fin N) ℤ)
  rw [hu] at this
  omega

private theorem w211186 {N : ℕ} {A B : MvPolynomial (Fin N) ℤ} (hA : A ≠ 0)
    (h : ¬ w456105 ![A, B]) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ A ∧ π ∣ B := by
  unfold w456105 at h
  push Not at h
  obtain ⟨q, hq, w396826⟩ := h
  have hinj : Function.Injective (map (σ := Fin N) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  have w004919 : q ∣ A.map (Int.castRingHom ℚ) := by simpa using hq 0
  have w713750 : q ∣ B.map (Int.castRingHom ℚ) := by simpa using hq 1
  have w106705 : A.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => hA (hinj (by rw [h0, map_zero]))
  have w190203 : q ≠ 0 := by
    rintro rfl
    exact w106705 (zero_dvd_iff.mp w004919)
  have w577688 : 0 < q.totalDegree := by
    by_contra h0
    apply w396826
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨isUnit_iff_ne_zero.mpr fun hc => w190203 ?_, Nat.eq_zero_of_not_pos h0⟩
    rw [hC, hc, C_0]
  obtain ⟨q₁, m, hm, hq₁⟩ := w899999 q
  have w201338 : q₁.totalDegree = q.totalDegree := by
    rw [← w742769, hq₁, totalDegree_mul_of_isDomain (by simpa using hm) w190203,
      totalDegree_C, zero_add]
  obtain ⟨π, hπ, w483497, w250957⟩ := w817149 (w201338 ▸ w577688)
  have key : ∀ P : MvPolynomial (Fin N) ℤ, q ∣ P.map (Int.castRingHom ℚ) → π ∣ P := by
    rintro P ⟨r, hr⟩
    obtain ⟨r₁, k, hk, hr₁⟩ := w899999 r
    have w728137 : q₁ * r₁ = C (m * k) * P := by
      apply hinj
      simp only [map_mul, map_C, hq₁, hr₁, hr]
      simp only [eq_intCast]
      ring
    have hπ' : π ∣ C (m * k) * P := w728137 ▸ dvd_mul_of_dvd_left w250957 r₁
    rcases hπ.dvd_or_dvd hπ' with hc | hc
    · have := totalDegree_le_of_dvd_of_isDomain hc (by simpa using mul_ne_zero hm hk)
      rw [totalDegree_C] at this
      omega
    · exact hc
  exact ⟨π, hπ, w483497, key A w004919, key B w713750⟩

private theorem w887398 {N : ℕ} (d : ℕ) :
    ∀ A B : MvPolynomial (Fin N) ℤ, A ≠ 0 → A.totalDegree ≤ d →
      ∃ g a b : MvPolynomial (Fin N) ℤ, A = g * a ∧ B = g * b ∧ w456105 ![a, b] := by
  induction d with
  | zero =>
    intro A B hA hd
    refine ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, ?_⟩
    by_contra h
    obtain ⟨π, -, w483497, w793743, -⟩ := w211186 hA h
    have := totalDegree_le_of_dvd_of_isDomain w793743 hA
    omega
  | succ d ih =>
    intro A B hA hd
    by_cases h : w456105 ![A, B]
    · exact ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, h⟩
    obtain ⟨π, hπ, w483497, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := w211186 hA h
    have hA' : A' ≠ 0 := right_ne_zero_of_mul hA
    have w795580 := totalDegree_mul_of_isDomain hπ.ne_zero hA'
    obtain ⟨g, a, b, rfl, rfl, hab⟩ := ih A' B' hA' (by omega)
    exact ⟨π * g, a, b, by ring, by ring, hab⟩

private theorem w549794 {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (h : w841495 e H P) (he : e ≤ e') (hH : H ≤ H') : w841495 e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem w449070 (n e H : ℕ) : H ≤ w924002 n e H := by
  unfold w924002
  have h1 : 1 ≤ 2 ^ ((e + 1) ^ n) := Nat.one_le_two_pow
  have h2 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  calc H = 1 * (1 * H) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 le_rfl)

private theorem w576495 (s n e H : ℕ) :
    w599867 (s + 1) n e H = (w133703 e + 1) ^ n *
      w760634 n e (w924002 (n + 1) e H) *
        w599867 s n e (w924002 (n + 1) e H) + H := rfl

private theorem w904842 (n e s : ℕ) :
    ∀ H, w599867 s n e H ≤ w599867 (s + 1) n e H := by
  induction s with
  | zero =>
    intro H
    rw [w576495]
    exact Nat.le_add_left _ _
  | succ s ih =>
    intro H
    rw [w576495 s, w576495 (s + 1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _

private theorem w926299 (w728137 : w063681) (w797531 : w836877)
    (w286148 : w629299) (n e : ℕ) :
    ∀ (s : ℕ) (G : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (H : ℕ), w456105 G →
      (∀ i, w841495 e H (G i)) →
        ∃ (u : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
          ∑ i, u i * G i = rename Fin.succ R ∧
          w841495 (w986041 (s + 1) e) (w599867 (s + 1) n e H) R := by
  intro s
  induction s with
  | zero =>
    intro G H hG hsize
    have hu : IsUnit ((G 0).map (Int.castRingHom ℚ)) :=
      hG _ (Fin.forall_fin_succ.mpr ⟨dvd_rfl, fun i => i.elim0⟩)
    have w795580 : (G 0).totalDegree = 0 := by
      rw [← w742769]
      exact (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have w736210 : G 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    have hC := totalDegree_eq_zero_iff_eq_C.mp w795580
    have hR : C ((G 0).coeff 0) ≠ (0 : MvPolynomial (Fin n) ℤ) := fun h =>
      w736210 (hC.trans (by rw [C_eq_zero] at h ⊢; exact h))
    refine ⟨fun _ => 1, C ((G 0).coeff 0), hR, ?_, ?_⟩
    · rw [Fin.sum_univ_one, one_mul, rename_C]
      exact hC
    · refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun m => ?_⟩
      have hH : H ≤ w599867 (0 + 1) n e H := by
        rw [w576495]
        exact Nat.le_add_left _ _
      rw [coeff_C]
      split_ifs
      · exact ((hsize 0).2 0).trans (by exact_mod_cast hH)
      · simp
  | succ s ih =>
    intro G H hG hsize
    by_cases w736210 : G 0 = 0
    · have htail : w456105 fun i : Fin (s + 1) => G i.succ := by
        intro q hq
        refine hG q (Fin.forall_fin_succ.mpr ⟨?_, hq⟩)
        rw [w736210, map_zero]
        exact dvd_zero q
      obtain ⟨u, R, hR, hsum, w585068⟩ := ih (fun i => G i.succ) H htail fun i => hsize _
      refine ⟨Fin.cons 0 u, R, hR, ?_, w549794 w585068 ?_ (w904842 n e _ H)⟩
      · rw [Fin.sum_univ_succ]
        simpa [w736210] using hsum
      · unfold w986041
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨g, a₀, a₁, h0, h1, hcop⟩ := w887398 _ (G 0) (G 1) w736210 le_rfl
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (h0 ▸ w736210)
    have w223527 : w841495 e (w924002 (n + 1) e H) g :=
      w797531 (n + 1) (G 0) g a₀ e H h0 w736210 (hsize 0)
    have w779763 : w841495 e (w924002 (n + 1) e H) a₀ :=
      w797531 (n + 1) (G 0) a₀ g e H (by rw [h0, mul_comm]) w736210 (hsize 0)
    have w255245 : w841495 e (w924002 (n + 1) e H) a₁ := by
      by_cases w417284 : G 1 = 0
      · have ha : a₁ = 0 := (mul_eq_zero.mp (h1.symm.trans w417284)).resolve_left hg0
        subst ha
        exact ⟨by simp, fun m => by simp⟩
      · exact w797531 (n + 1) (G 1) a₁ g e H (by rw [h1, mul_comm]) w417284 (hsize 1)
    obtain ⟨α, β, r, hr, hαβ, w925727⟩ :=
      w286148 n a₀ a₁ e (w924002 (n + 1) e H) hcop w779763 w255245
    let F : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons g fun i => G i.succ.succ
    have w496520 : w456105 F := by
      intro q hq
      apply hG q
      have w377427 : q ∣ g.map (Int.castRingHom ℚ) := by simpa [F] using hq 0
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩⟩
      · rw [h0, map_mul]
        exact w377427.mul_right _
      · rw [Fin.succ_zero_eq_one, h1, map_mul]
        exact w377427.mul_right _
      · simpa [F] using hq i.succ
    have w639515 : ∀ i, w841495 e (w924002 (n + 1) e H) (F i) := by
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
      · simpa [F] using w223527
      · simpa [F] using w549794 (hsize _) le_rfl (w449070 _ _ _)
    obtain ⟨w, R', hR', w317757, w647849⟩ := ih F (w924002 (n + 1) e H) w496520 w639515
    refine ⟨Fin.cons (w 0 * α) (Fin.cons (w 0 * β) fun i => rename Fin.succ r * w i.succ),
      r * R', mul_ne_zero hr hR', ?_, ?_⟩
    · rw [map_mul, ← w317757]
      simp only [Fin.sum_univ_succ, F, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, h0,
        h1]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      rw [← hαβ]
      ring
    · refine w549794 (w728137 n r R' _ _ _ _ w925727 w647849) (le_of_eq ?_) ?_
      · unfold w986041
        ring
      · rw [w576495 (s + 1)]
        exact Nat.le_add_right _ _

theorem w285334 : w348957 := by
  intro w728137 w797531 w286148 n s G e H hG hsize
  cases s with
  | zero =>
    exfalso
    have hu : IsUnit (X 0 : MvPolynomial (Fin (n + 1)) ℚ) := hG _ fun i => i.elim0
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [totalDegree_X] at this
    exact one_ne_zero this
  | succ s => exact w926299 w728137 w797531 w286148 n e s G H hG hsize

end w387988.w703637
