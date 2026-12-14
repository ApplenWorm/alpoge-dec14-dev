module
public import P.M55670
public import P.M32452
public import P.M27647
public import P.M37490

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130 w831822

namespace w896987

private theorem w585398 {σ : Type} (f : MvPolynomial σ ℤ) (j : σ) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hc : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h1 := le_totalDegree (mem_support_iff.mpr hc)
  have e : (m + Finsupp.single j 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  simp only [e] at h1
  omega

private theorem w890529 {σ n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a b, (M a b).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a, (M (σ' a) a).totalDegree ≤ ∑ _a : n, D := Finset.sum_le_sum fun a _ => h _ _
    _ = Fintype.card n * D := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : v897773 ι)

omit [Fintype ι] in
private theorem w911947 :
    ∃ q : MvPolynomial ι ℤ,
      V.Δ = (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det * q ∧
        q.totalDegree ≤ V.Δ.totalDegree := by
  obtain ⟨q, hq⟩ := V.w245440
  by_cases hM : (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0
  · exact ⟨0, by rw [hq, hM, zero_mul, mul_zero], by simp⟩
  by_cases w190203 : q = 0
  · exact ⟨0, by rw [hq, w190203], by simp⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, totalDegree_mul_of_isDomain hM w190203]
  omega

private def w996887 : V.dependent → v129527 (w080701.w702044 p) (fun _ : ι => 2) :=
  fun j => X (w830928 (j : ι))

private theorem w884392 {s : ℕ} (hs : V.w016848 s) :
    ∃ E : ℕ, E ≤ w948098 s ∧ ∀ (p : ℕ) [Fact p.Prime] (l : ι),
    ∃ L, v702672 p V 1 (p * E) L ∧
      V.w647281 p * X (w830928 l) - w298478 _ L ∈ w729699 p V E := by
  obtain ⟨q, hq, w577688⟩ := w911947 V
  set w922881 := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with w229801
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (w922881.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, ?_, ?_⟩
  · have hn : Fintype.card V.dependent ≤ s := by
      rw [Fintype.card_coe]
      exact V.dependent.card_le_univ.trans hs.1
    have hm : Fintype.card ι ≤ s := hs.1
    have w777573 : V.Δ.totalDegree ≤ s := hs.2.2.1
    have hpd : ∀ i (j : ι), (pderiv j (V.eqn i)).totalDegree ≤ s := fun i j =>
      (w585398 _ _).trans (hs.2.1 i).1
    have hadj : ∀ d i, (w922881.adjugate d i).totalDegree ≤ Fintype.card V.dependent * s := by
      intro d i
      rw [Matrix.adjugate_apply]
      refine w890529 _ _ fun a b => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hb : b = d
        · subst hb
          simp
        · simp [hb]
      · simpa [w229801] using hpd a b
    have h1 : ∑ d, ∑ i, (w922881.adjugate d i).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card V.dependent * (Fintype.card V.dependent * s)) :=
      calc ∑ d, ∑ i, (w922881.adjugate d i).totalDegree
          ≤ ∑ _d : V.dependent, ∑ _i : V.dependent, Fintype.card V.dependent * s :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => hadj d i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card ι * s) :=
      calc ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree
          ≤ ∑ _i : V.dependent, ∑ _j : ι, s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpd i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : ∑ i, (V.eqn i).totalDegree ≤ Fintype.card V.dependent * s :=
      calc ∑ i, (V.eqn i).totalDegree ≤ ∑ _i : V.dependent, s :=
            Finset.sum_le_sum fun i _ => (hs.2.1 i).1
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have g1 := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul_right s hn))
    have g2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right s hm)
    have w731638 := Nat.mul_le_mul_right s hn
    have hqs : q.totalDegree ≤ s := w577688.trans w777573
    have w745764 : E ≤ s + s * (s * (s * s)) + s * (s * s) + s * s + s := by
      rw [hE]
      omega
    refine w745764.trans ?_
    simp only [w948098]
    nlinarith [Nat.zero_le (s * (s * (s * s))), Nat.zero_le (s * (s * s)), Nat.zero_le (s * s)]
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (w080701.w702044 p) :=
      (frobenius (MvPolynomial ι (w080701.w702044 p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (w080701.w702044 p)) g ^ p := fun g => rfl
    have w992415 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (w889084 _ g))
    let ψ : MvPolynomial ι ℤ →+* v129527 (w080701.w702044 p) (fun _ : ι => 2) :=
      (w189317 (w080701.w702044 p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = w199037 p _ _ (map (Int.castRingHom (w080701.w702044 p)) g) := fun g => by
      rw [w299038]
      rfl
    choose h w768426 hrel using fun i => w727971 p V i
    let w452126 : V.dependent → MvPolynomial ι (MvPolynomial ι (w080701.w702044 p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (w922881.adjugate d i)) * w452126 i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have w578794 : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hS2 : ∀ i, (w922881.adjugate d i).totalDegree ≤
          ∑ d', ∑ i', (w922881.adjugate d' i').totalDegree := fun i =>
        (Finset.single_le_sum (f := fun i' => (w922881.adjugate d i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun d' => ∑ i', (w922881.adjugate d' i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
      have w415827 : ∀ i, v702672 p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (w452126 i) := by
        intro i
        refine v702672.add p V (v702672.v078602 p V _ _ fun j hj => ?_) ?_
        · refine v702672.mono p V (v702672.mul p V (w569698 p V _)
            (w871035 p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (w992415 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine v702672.mono p V (w569698 p V _) (Nat.zero_le _) ?_
          have := (w768426 i).trans (Nat.mul_le_mul_left p (w578794 i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have w662413 : v702672 p V 1 (p * (∑ d', ∑ i', (w922881.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (w922881.adjugate d i)) * w452126 i) := by
        refine v702672.v078602 p V _ _ fun i _ => ?_
        refine v702672.mono p V (v702672.mul p V (w569698 p V _) (w415827 i)) le_rfl ?_
        have := (w992415 (w922881.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine v702672.mono p V (v702672.v480196 p V
        (v702672.mul p V (w569698 p V (φ q)) w662413)) le_rfl ?_
      have hq' := w992415 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (w922881.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * w922881.adjugate d i), fun i => ?_, ?_⟩
      · refine w282860 (w679654 p _ (φ (q * w922881.adjugate d i))) ?_
        have hS2 : (w922881.adjugate d i).totalDegree ≤
            ∑ d', ∑ i', (w922881.adjugate d' i').totalDegree :=
          (Finset.single_le_sum (f := fun i' => (w922881.adjugate d i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d' => ∑ i', (w922881.adjugate d' i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
        have w560602 : q.totalDegree + (w922881.adjugate d i).totalDegree ≤ E := by rw [hE]; omega
        have w531508 : (φ (q * w922881.adjugate d i)).totalDegree ≤ p * E :=
          (w992415 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans w560602))
        have w142267 : ((φ (q * w922881.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast w531508
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix w922881 with w347918
        have hadj : ∀ i, ψ (w922881.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [w347918, ← RingHom.map_adjugate]
          rfl
        have w557112 : V.w647281 p = Mat.det * ψ q := by
          rw [v897773.w647281, ← hψ, hq, map_mul, RingHom.map_det]
        have w220781 : ∀ i, (V.v064536 p i).coeff 1 =
            Matrix.mulVec Mat (w996887 p V) i + w298478 _ (w452126 i) := fun i => by
          rw [hrel i]
          simp only [w452126, map_add, map_sum, map_mul, w523936, Matrix.mulVec, dotProduct,
            w996887, w347918, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w229801]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [w298478, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : w298478 _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => w298478 _ (w452126 i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, w523936, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * w922881.adjugate d i) * (V.v064536 p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.v064536 p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.v064536 p i).coeff 1) =
            Matrix.mulVec Mat (w996887 p V) + (fun i => w298478 _ (w452126 i))
              from funext w220781,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, w557112]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w996887, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (w080701.w702044 p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine v702672.mono p V (v702672.mul p V (w569698 p V _) (w871035 p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (w080701.w702044 p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (w889084 _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.w647281 p * X (w830928 l) -
          w298478 _ (C (map (Int.castRingHom (w080701.w702044 p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, w523936, w382182, map_pow]
        simp [w298478]
      rw [e]
      exact w317318 p V _

omit [Fintype ι] in
private theorem w619877 (N₀ : ℕ) (w568087 : ℝ) (w546330 : 0 ≤ w568087) (k : ℕ)
    (hL : ∀ l, ∃ L, v702672 p V 1 (p * N₀) L ∧
      V.w647281 p * X (w830928 l) - w298478 _ L ∈ w729699 p V w568087)
    (a : v174850 (fun _ : ι => 2)) (ha : v957260 p 1 a ≤ k) :
    v469218 p V (w601653 a) (w086128 a + w601653 a * (p * N₀))
      ((w086128 a : ℝ) / p +
        w601653 a * (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [w086128, w601653] using w798129 p V
  | single_add v e a _ _ ih =>
    have h1 : v957260 p 1 (Finsupp.single v e + a) = v957260 p 1 (Finsupp.single v e) + v957260 p 1 a :=
      map_add _ _ _
    have w361782 : 0 ≤ v957260 p 1 (Finsupp.single v e) := w073840 (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := w192650 p (Finsupp.single v e + a)
    have e1 : w601653 (Finsupp.single v e + a) = e * v.1.2 + w601653 a := by
      rw [w601653, w601653, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : w086128 (Finsupp.single v e + a) = e * (1 - v.1.2) + w086128 a := by
      rw [w086128, w086128, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := v469218.w761549 p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine v469218.v558824 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, w836084, w251804⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have w333658 : (0 : ℝ) ≤ (w086128 a : ℝ) / p := by positivity
      have hR : ((w086128 a + w601653 a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (w601653 a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have w671154 : ((e + w601653 a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have w579332 : (w086128 a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + w601653 a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right w671154 (by positivity)
        push_cast at w671154 hN ⊢
        rw [add_div, add_div]
        have : ((w601653 a : ℝ) * (p * N₀)) / p = w601653 a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (w086128 a : ℝ) / p +
          w601653 a * (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := v469218.w360424 p V iha hκ w546330 l L w836084 w251804 e hR
      rw [show e + w601653 a = w601653 a + e by ring]
      refine v469218.v558824 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

private theorem w548965 {s : ℕ} (hs : V.w016848 s) (k : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (A : v129527 (w080701.w702044 p) (fun _ : ι => 2)), A ∈ w271546 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p)))
      (B : V.dependent → v129527 (w080701.w702044 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * w345505 s k) ∧
      (∀ i, B i ∈ w271546 p _ _ 1 (w012433 s k)) ∧
      V.w647281 p ^ k * A = w298478 _ Q + ∑ i, B i * (V.v064536 p i).coeff 1 := by
  obtain ⟨N₀, hN₀, hL⟩ := w884392 V hs
  have w777573 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hc : k + N₀ * k + k * V.Δ.totalDegree ≤ w345505 s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k w777573
    simp only [w345505]
    nlinarith
  have hk₂ : k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree ≤
      w012433 s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k w777573
    have inner : N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k) ≤
        w948098 s + s + 1 + w345505 s k + k := by
      simp only [w345505]
      nlinarith
    have c2 := Nat.mul_le_mul_right k inner
    simp only [w012433]
    omega
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w220495 : ∀ a ∈ A.support, v469218 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : v957260 p 1 a ≤ k := (w606670.1 hA) a ha
    have hc := w192650 p a
    have w333658 : (0 : ℝ) ≤ (w086128 a : ℝ) / p := by positivity
    have hs : (w601653 a : ℝ) ≤ k := by linarith
    have w579332 : (w086128 a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ w601653 a := by positivity
      linarith
    have hz' : w086128 a ≤ p * k := by
      have : (w086128 a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at w579332
        linarith
      exact_mod_cast this
    have hs' : w601653 a ≤ k := by exact_mod_cast hs
    have h1 := w619877 p V N₀ N₀ (by positivity) k (hL p) a hda
    have h2 := v469218.w924550 p V h1 (k - w601653 a)
    rw [show w601653 a + (k - w601653 a) = k by omega] at h2
    have h3 := v469218.v338785 p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine v469218.v558824 p V h3 ?_ ?_
    · have a1 : w601653 a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - w601653 a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have w099518 : ((k - w601653 a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have w747348 : (w601653 a : ℝ) * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have w583709 : ((k - w601653 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right w099518 (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (v174850 (fun _ : ι => 2)), s ⊆ A.support →
      v469218 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using w047626 p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact v469218.add p V (w220495 a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  have w742201 : ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k +
      k * V.Δ.totalDegree : ℕ) : ℝ) ≤ (w012433 s k : ℝ) := by exact_mod_cast hk₂
  have w539228 := v469218.v558824 p V hfin (Nat.mul_le_mul_left p hc) w742201
  obtain ⟨Q, hQ, B, hB, hBe⟩ := w539228
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => hB i, ?_⟩
  rw [← hBe]
  ring

end w896987

open w896987

theorem w106476 : w645302 := by
  intro T C hM ι _ _ V s k hs p _ _ A hA w307406
  obtain ⟨Q, B, hQ, hB, w214820⟩ := w548965 V hs k p A hA
  set c := w345505 s k with hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have w777573 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have w382668 : ∀ m, (Q.coeff m).totalDegree ≤ p * c := fun m => by
    by_cases hm : m ∈ Q.support
    · exact (hQ m hm).2.2
    · rw [notMem_support_iff.1 hm, totalDegree_zero]
      exact Nat.zero_le _
  have hQp : ∀ m, (Q.coeff m).totalDegree + 1 ≤ p * (c + 1) := fun m => by
    have := w382668 m
    rw [Nat.mul_succ]
    omega
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (w080701.w702044 p),
      (∀ i, (c' i).totalDegree ≤ C s * ((Q.coeff m).totalDegree + 1)) ∧
      map (Int.castRingHom (w080701.w702044 p)) V.Δ ^ (T s * ((Q.coeff m).totalDegree + 1)) *
          Q.coeff m = ∑ i, c' i * map (Int.castRingHom (w080701.w702044 p)) (V.eqn i) :=
    fun m => hM ι V s hs (w080701.w702044 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      w007492 p V A w307406 k Q B (fun m hm => (hQ m hm).1) w214820 m S x hx hΔ)
  choose c' w421098 w964291 using hm
  set Δ' := map (Int.castRingHom (w080701.w702044 p)) V.Δ with w870431
  set N := p * (T s * (c + 1)) with hN
  have w354342 : ∀ m, T s * ((Q.coeff m).totalDegree + 1) ≤ N := fun m => by
    calc T s * ((Q.coeff m).totalDegree + 1) ≤ T s * (p * (c + 1)) :=
          Nat.mul_le_mul_left _ (hQp m)
      _ = N := by rw [hN]; ring
  have key : ∀ m, V.w647281 p ^ (T s * (c + 1)) * w189317 (w080701.w702044 p) (Q.coeff m) =
      ∑ i, w189317 (w080701.w702044 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i) *
          (V.v064536 p i).coeff 0 := by
    intro m
    rw [w382182, ← pow_mul, ← map_pow, ← map_mul]
    have e : Δ' ^ (p * (T s * (c + 1))) * Q.coeff m =
        Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) *
          (Δ' ^ (T s * ((Q.coeff m).totalDegree + 1)) * Q.coeff m) := by
      rw [← mul_assoc (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))), ← pow_add,
        Nat.sub_add_cancel (w354342 m)]
    rw [e, w964291 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w900127, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, w887490 (w080701.w702044 p) m *
        w189317 (w080701.w702044 p) (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
    else V.w647281 p ^ (T s * (c + 1)) * B i, ?_, ?_⟩
  · intro i j
    have hk₂ : (0 : ℝ) ≤ (w012433 s k : ℝ) := by positivity
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m w710219 => ?_
      have h1 := w706297 p (w080701.w702044 p) m
      have h2 := w679654 p (w080701.w702044 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
      refine w282860 (w294710 h1 h2) ?_
      have w795580 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree ≤
          p * ((c + 1) * (s * T s + C s)) := by
        have a1 := totalDegree_mul (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))) (c' m i)
        have a2 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))).totalDegree ≤
            (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w889084 _ _))
        have a3 : (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree ≤ N * s :=
          Nat.mul_le_mul (Nat.sub_le _ _) w777573
        have w560602 : (c' m i).totalDegree ≤ C s * (p * (c + 1)) :=
          (w421098 m i).trans (Nat.mul_le_mul_left _ (hQp m))
        have w531508 : N * s + C s * (p * (c + 1)) = p * ((c + 1) * (s * T s + C s)) := by
          rw [hN]; ring
        omega
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m w710219).2.1
      have hq : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
          ℝ) / p ≤ ((c + 1) * (s * T s + C s) : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
            ℝ) ≤ (p : ℝ) * (((c + 1) * (s * T s + C s) : ℕ) : ℝ) := by exact_mod_cast w795580
        linarith
      simp only [w360374, ← hc]
      push_cast at hq ⊢
      have : (0 : ℝ) ≤ s := by positivity
      linarith
    · simp only [hj, ite_false]
      have h1 : V.w647281 p ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 V.Δ.totalDegree := by
        rw [w382182]
        refine w282860 (w539713 (w679654 p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast w889084 _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine w282860 (w294710 (w539713 h1 (T s * (c + 1))) (hB i)) ?_
      have w083233 : T s * (c + 1) * V.Δ.totalDegree + w012433 s k ≤
          w360374 T C s k := by
        have a := Nat.mul_le_mul_left (T s * (c + 1)) w777573
        simp only [w360374, ← hc]
        nlinarith
      have hr : (((T s * (c + 1) * V.Δ.totalDegree + w012433 s k : ℕ)) : ℝ) ≤
          (w360374 T C s k : ℝ) := by exact_mod_cast w083233
      push_cast at hr ⊢
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [show w549131 T s k = T s * (c + 1) + k by
      simp only [w549131, ← hc]; ring]
    rw [pow_add, mul_assoc, w214820, mul_add, w784932, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end w439130.w611278

