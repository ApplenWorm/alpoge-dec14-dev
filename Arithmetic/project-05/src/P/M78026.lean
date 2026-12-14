module
public import P.M22726
public import P.M04861
public import P.M26918
public import P.M32628
public import P.M76497

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial

namespace w056450

theorem w586498 {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : w439130.V.w618655.v992012 g q) (hg : g ≤ g') :
    w439130.V.w618655.v992012 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w660724 {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} (h : w605312 g θ ρ ω) (hg : g ≤ g') :
    w605312 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, w611074, w741145⟩, h3, h4, h5, w911673, h7, w376869⟩ := h
  refine ⟨h1, ⟨μ, hμ, w586498 w611074 hg, w741145⟩, h3.trans hg, h4.trans hg, h5.trans hg, w911673.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, w586498 hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := w376869 a b l
    exact ⟨q, w586498 hq hg, e⟩

theorem w758507 (g : ℕ) : g ≤ w738265 g := by
  unfold w738265
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w207266 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ w738265 g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold w738265
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w292204 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ w738265 g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ w738265 g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold w738265
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem w908918 [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → w982162 r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (w982162 r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (w377981 (w p.1 p.2)).support,
        logHeight₁ ((w377981 (w p.1 p.2)).coeff α) ≤
      (w738265 g : ℝ) ^ 4 * t + (w738265 g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := w292204 hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (w982162 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (w971461 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have w712323 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, w902749⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← w902749] at hN w712323 hK1 hK2
  obtain ⟨w506766, w041735⟩ : ∃ w506766 : ℝ, w506766 = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← w041735] at hw ⊢
  have w418463 : 0 ≤ w506766 := by
    rw [w041735]
    exact Nat.cast_nonneg _
  obtain ⟨Y, w850221⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * w506766 := ⟨_, rfl⟩
  rw [← w850221] at hw
  have hY : 0 ≤ Y := by
    rw [w850221]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) w418463)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (w377981 (w p.1 p.2)).support, logHeight₁ ((w377981 (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * w506766) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have w133564 : (Fintype.card (w982162 r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * w506766 ≤ N * Y + N ^ 2 * w506766 :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) w418463)
    calc ∑ α ∈ (w377981 (w d i)).support, logHeight₁ ((w377981 (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := w950488 _
      _ ≤ ∑ _e : w982162 r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * w506766) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (w982162 r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * w506766) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * w506766) := mul_le_mul w133564 hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) w418463)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast w712323
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * w506766) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * w506766)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * w506766)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) w418463)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * w506766 := by
        rw [w850221]
        ring
    _ ≤ (w738265 g : ℝ) ^ 4 * t + (w738265 g : ℝ) ^ 5 * w506766 :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) w418463)

theorem w707181 {a c S t δ w506766 q w652651 w488775 : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (w418463 : 0 ≤ w506766) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * w506766) (h : w652651 ≤ a * (c + S) + w488775 * δ) :
    w652651 ≤ a * q ^ 4 * (c + t) + (w488775 + a * q ^ 5 * w506766) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * w506766 ≤ q ^ 5 * w506766 * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) w418463) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * w506766 * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end w056450

open w056450 w473788 in
theorem w154102 : w056450 := by
  intro A B w696303 g k _ _ θ r ι ι' _ _ ρ hρ ω G w217862 w005232 hD w451795 σ w845741 hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.v915263 (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have w342608 : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.v753664 fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, w611074, w741145⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs w579418 w774704 using fun d : Fin (g ^ 2 + 1) =>
    w078815 hμ w611074 w741145 hσ w451795 F F' E y' b w342608 (d : ℕ)
  have w649988 : v178736 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => w377981 (w p.1 p.2) :=
    fun p => ⟨_, w073466 _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (w982162 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (w971461 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ w738265 g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (w207266 hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have w795580 : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (w377981 (w p.1 p.2)).totalDegree ≤ w738265 g :=
    fun p => (w073466 _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ w738265 g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (w207266 hr))
      omega)
  have w926984 : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have w408410 : P.w662836 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => w377981 (w p.1 p.2) := by
    rw [v294081.v753664.w660725 w649988 hP]
    rintro ⟨d, i⟩
    rw [w782574]
    refine (w579418 d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', w792420, hPQ'⟩ := w293914 hρ G w845741 ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := w000047 hρ G w845741 hP w792420 hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases w696303 (w738265 g) k θ r ι _ ρ hρ ω G w217862 w005232 (w660724 hD (w758507 g)) F E _ w649988 hcard
    w795580 z P hP w408410 with ⟨H, hH, w276386⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := w276386 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := v294081.w627354 (P + c)
    rw [v294081.v753664.w660725 w649988 hx] at hon
    refine w624584 hρ G w845741 hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (w767410 (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (w579418 ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← w782574]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (w767410 (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := w741087 (hσ i) (w451795 j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := w908918 hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := w774704 d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have w094685 : (1 : ℝ) ≤ w738265 g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold w738265; positivity)
    have := w707181 (Nat.cast_nonneg _) (ω.w522358 z) (Nat.cast_nonneg _) w094685 hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end w387988.w430892
