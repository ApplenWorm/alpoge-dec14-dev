module
public import P.M27647
public import P.M37490

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

namespace w831822

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : v897773 ι)

private def w996887 : V.dependent → v129527 (w080701.w702044 p) (fun _ : ι => 2) :=
  fun j => X (w830928 (j : ι))

omit [Fintype ι] in
private theorem w884392 [Finite ι] : ∃ N₀ w568087 : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (l : ι), ∃ L, v702672 p V 1 (p * N₀) L ∧
      V.w647281 p * X (w830928 l) - w298478 _ L ∈ w729699 p V w568087 := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := V.w245440
  set w922881 := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with w229801
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (w922881.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, E, ?_⟩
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
    have hS2 : ∀ i, (w922881.adjugate d i).totalDegree ≤
        ∑ d', ∑ i', (w922881.adjugate d' i').totalDegree := fun i =>
      (Finset.single_le_sum (f := fun i' => (w922881.adjugate d i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun d' => ∑ i', (w922881.adjugate d' i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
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
        have w560602 : q.totalDegree + (w922881.adjugate d i).totalDegree ≤ E := by
          have := hS2 i
          rw [hE]; omega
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

omit [Fintype ι] in
private theorem w548965 [Finite ι] (k : ℕ) : ∃ c k₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (A : v129527 (w080701.w702044 p) (fun _ : ι => 2)), A ∈ w271546 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p)))
      (B : V.dependent → v129527 (w080701.w702044 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * c) ∧
      (∀ i, B i ∈ w271546 p _ _ 1 k₂) ∧
      V.w647281 p ^ k * A = w298478 _ Q + ∑ i, B i * (V.v064536 p i).coeff 1 := by
  obtain ⟨N₀, w568087, hL⟩ := w884392 V
  refine ⟨k + N₀ * k + k * V.Δ.totalDegree,
    k + (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree, ?_⟩
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w220495 : ∀ a ∈ A.support, v469218 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
    have h1 := w619877 p V N₀ w568087 (by positivity) k (hL p) a hda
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
      have w747348 : (w601653 a : ℝ) * (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have w583709 : ((k - w601653 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right w099518 (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (v174850 (fun _ : ι => 2)), s ⊆ A.support →
      v469218 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (w568087 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
  obtain ⟨Q, hQ, B, hB, hBe⟩ := hfin
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => ?_, ?_⟩
  · exact_mod_cast hB i
  · rw [← hBe]
    ring

end w831822

open w831822

theorem w298939 : w485926 := by
  intro hS ι _ _ V k
  obtain ⟨T₀, K₀, p₁, hT⟩ := hS ι V
  obtain ⟨c, k₂, hE⟩ := w548965 V k
  refine ⟨k + 1, k + k₂ + V.Δ.totalDegree + c + K₀, max p₁ T₀, ?_⟩
  intro p _ hp A hA w307406
  obtain ⟨Q, B, hQ, hB, w214820⟩ := hE p A hA
  have hp₁ : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpT : T₀ ≤ p := (le_max_right _ _).trans hp.le
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (w080701.w702044 p),
      (∀ i, (c' i).totalDegree ≤ (Q.coeff m).totalDegree + K₀) ∧
      map (Int.castRingHom (w080701.w702044 p)) V.Δ ^ T₀ * Q.coeff m =
        ∑ i, c' i * map (Int.castRingHom (w080701.w702044 p)) (V.eqn i) :=
    fun m => hT p hp₁ (w080701.w702044 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      w007492 p V A w307406 k Q B (fun m hm => (hQ m hm).1) w214820 m S x hx hΔ)
  choose c' w421098 w964291 using hm
  set Δ' := map (Int.castRingHom (w080701.w702044 p)) V.Δ with w870431
  have key : ∀ m, V.w647281 p * w189317 (w080701.w702044 p) (Q.coeff m) =
      ∑ i, w189317 (w080701.w702044 p) (Δ' ^ (p - T₀) * c' m i) * (V.v064536 p i).coeff 0 := by
    intro m
    rw [w382182, ← map_pow, ← map_mul]
    have e : Δ' ^ p * Q.coeff m = Δ' ^ (p - T₀) * (Δ' ^ T₀ * Q.coeff m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hpT]
    rw [e, w964291 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w900127, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, w887490 (w080701.w702044 p) m *
        w189317 (w080701.w702044 p) (Δ' ^ (p - T₀) * c' m i)
    else V.w647281 p * B i, ?_, ?_⟩
  · intro i j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m w710219 => ?_
      have h1 := w706297 p (w080701.w702044 p) m
      have h2 := w679654 p (w080701.w702044 p) (Δ' ^ (p - T₀) * c' m i)
      refine w282860 (w294710 h1 h2) ?_
      have w795580 : (Δ' ^ (p - T₀) * c' m i).totalDegree ≤
          p * (V.Δ.totalDegree + c + K₀) := by
        have a1 := totalDegree_mul (Δ' ^ (p - T₀)) (c' m i)
        have a2 : (Δ' ^ (p - T₀)).totalDegree ≤ (p - T₀) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w889084 _ _))
        have a3 := w421098 m i
        have w560602 := (hQ m w710219).2.2
        have w531508 : (p - T₀) * V.Δ.totalDegree ≤ p * V.Δ.totalDegree :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have w142267 : K₀ ≤ p * K₀ := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
        nlinarith
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m w710219).2.1
      have hq : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) / p ≤
          (V.Δ.totalDegree + c + K₀ : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) ≤
            (p : ℝ) * ((V.Δ.totalDegree + c + K₀ : ℕ) : ℝ) := by exact_mod_cast w795580
        linarith
      push_cast at hq ⊢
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
      refine w282860 (w294710 h1 (hB i)) ?_
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      have : (0 : ℝ) ≤ c := by positivity
      have : (0 : ℝ) ≤ K₀ := by positivity
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [pow_succ', mul_assoc, w214820, mul_add, w784932, Finset.mul_sum, Finset.mul_sum]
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
