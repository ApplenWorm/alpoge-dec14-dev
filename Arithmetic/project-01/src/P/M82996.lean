module
public import P.M64009
public import P.M27436
public import P.M19482
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w364882
open MvPolynomial w439130.V.w618655

section w991617
variable {σ : Type}

theorem w175792 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P 0).1 h hP

theorem w961192 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm

theorem w558296 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w018077 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem w589133 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) ∧ v992012 (s.card * g) (∏ i ∈ s, f i) :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem w979175 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w175792 h (hq.2 k)⟩

end w991617

theorem w198150.w889322.mono' {E : w198150} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.w889322 g w) (h : g ≤ g') : E.w889322 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => w968506 h (hw.2.2 l)⟩

theorem w231377 {G : ℕ → ℕ} (hG : w767388 G) (hInt : v074912.Integral G)
    (w362630 : v074912.Quot G) (E : w198150) (s r : ℕ) (u : Fin r → E.K) (hu : E.w889322 s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, w854558 s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ w596923 (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.w889322 s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W w939007 w040182 w292249 hWr using hW
  have hs1 : s ≤ G s := (w767388.v269580 hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    w964475 (w362630 E (G s) Empty Empty.elim _ (hc _ hs1)
      ((w292249 t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose w342685 w477336 w996090 w251456 hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ w420833 r (G s)) with hS
  obtain ⟨N, w595136, w729679, w990699⟩ := w387302 S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) w342685 w477336 (G (G s))
    (fun t _ => w996090 t) (fun t _ => w251456 t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact w990699 _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := w040182 l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (w828458 (w292249 l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => w366514 u (W l) (w939007 l) (x l) (hWr l) N (G s) B w729679
    (w040182 l) (fun k => (w292249 l k).1) (hz l)
  choose P w022361 w866833 hPb w895930 using hP
  have w261492 : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := w767388.w188650 hG s; omega
  have w490360 : G s + 1 ≤ G^[2] s := w767388.v707039 hG (i := 1) le_rfl w261492
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := w767388.v049081 hG w490360 (hr.trans (w767388.w016201 hG 2 s))
    have w694113 : (G s + 1) * (w420833 r (G s)).card ≤ G^[4] s :=
      w767388.v904578 hG (w767388.up hG w490360 (by norm_num)) ((w827985 r (G s)).trans e2)
    have w033666 : Fintype.card κ * ((G s + 1) * (w420833 r (G s)).card) ≤ G^[5] s :=
      w767388.v904578 hG (hκ.trans (w767388.w016201 hG 4 s)) w694113
    simpa [S, Finset.card_product] using w033666
  have w349498 : B ≤ G^[6] s := w767388.v904578 hG (w767388.w324033 hG (i := 2) (by norm_num) le_rfl) hcard
  have w743545 : 2 ^ B ≤ G^[7] s := w767388.w089393 hG w349498
  have w700477 : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := w767388.v707039 hG (hr.trans (w767388.w016201 hG 6 s)) w349498
    have e2 : r + B + 1 ≤ G^[8] s := w767388.v707039 hG e1 ((Nat.one_le_two_pow).trans w743545)
    have w694113 : G s + 1 ≤ G^[8] s := w767388.up hG w490360 (by norm_num)
    exact w767388.v904578 hG e2 w694113
  refine ⟨N, P, w595136, (w729679.trans w743545).trans (w767388.w324033 hG (by norm_num) le_rfl), fun l =>
    ⟨w022361 l, w979175 w700477 (hPb l), w895930 l⟩⟩

theorem w117881 {G : ℕ → ℕ} (hG : w767388 G) (w951566 : v074912.Span G) (w362630 : v074912.Quot G)
    (E : w198150) (s m : ℕ) (θ x : E.K) (hθ : E.w889322 s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.w889322 s E.y) (hx : w854558 s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, w854558 (G s) E.y (a j) ∧ v992012 (G (G s)) (p j) ∧ v992012 (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := w951566 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, w913216 (G (G s)) E.y (a j) := fun j =>
    w362630 E (G s) E.τ E.y (a j) (w198150.w889322.mono' hy (w767388.v269580 hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' w190203 hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, w190203 j, hpq j⟩⟩

theorem w210538 : w029952 := by
  intro G G' hL hS w790653 hPL w572634 E g ι _ w hw
  classical
  obtain ⟨⟨w571516, w890316, w531083, -, w362630, w951566, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : w767388 G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have w180749 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w767388.w324033 hG h le_rfl
  have w131021 : ∀ k, g ≤ G^[k] g := fun k => w767388.w016201 hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := w767388.w188650 hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.w889322 s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, w594631, hind, w998500⟩ := w790653 E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with w428303
  have hu : AlgebraicIndependent ℚ u := w003836 hind
  have hr : r ≤ G g := by simpa using w594631.2.1
  have w605728 : ∀ k, 1 ≤ k → E.w889322 (G^[k] g) u := fun k hk =>
    w198150.w889322.mono' w594631 (by simpa using w180749 (i := 1) hk)
  have hw' : ∀ k, E.w889322 (G^[k] g) w := fun k => w198150.w889322.mono' hw (w131021 k)
  obtain ⟨N, P, w595136, w729679, hP⟩ := w231377 hG hInt w362630 E (G g) r u w594631 w
    (hw.2.1.trans (w767388.v269580 hG g).le) (fun l => w968506 (w767388.v269580 hG g).le (hw.2.2 l)) w998500
  have w298972 : N ≤ G^[10] g := w729679
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w w594631 (w198150.w889322.mono' hw (w767388.v269580 hG g).le)
    fun l => w206781 (w998500 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with w370961
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with w394272
  have hθ : θ = (N : E.K) * ϑ := by
    rw [w394272, w370961, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with w348665
  have w331069 : aeval w prim = θ := by
    simp only [w348665, w394272, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have w171409 : v992012 (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (w767388.v904578 hG w298972 ((hn l).trans (w180749 (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine w175792 ?_ (w407962 _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := w767388.v707039 hG le_rfl (pos 10)
    exact w767388.v707039 hG e1 ((hw.2.1.trans (w131021 12)))
  obtain ⟨M, w426712, hM⟩ := v633926 hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have w186900 : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have w299800 : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (w998500 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have w262175 : ∀ j, j ≤ G^[23] g → w854558 (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : v992012 (G^[24] g) (prim ^ j) :=
      w175792 (w767388.v904578 hG hj (w180749 (i := 13) (j := 23) (by norm_num)))
        (w018077 w171409 j)
    rw [← it]
    refine (w890316 E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using w961192 (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [w331069]
  have w382508 : w854558 (G^[14] g) E.y θ := by
    rw [← it]
    refine (w890316 E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, w171409, ?_, by simp, ?_⟩
    · simpa using w961192 (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [w331069]
  obtain ⟨w054243, w126093, w948783, -, w030011⟩ := w231377 hG hInt w362630 E (G^[14] g) r u
    (w605728 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => w382508) fun _ => w299800
  have hm : M.natDegree ≤ G^[23] g := by
    refine (w277588 u M θ hM (w126093 ()) (w030011 ()).1 w054243 w948783.ne' (w030011 ()).2.2).trans ?_
    have := (w030011 ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have w578199 : ∀ x : E.K, w854558 (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      w854558 (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine w531083 E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (w325191 hxi)
    · simpa using w767388.v707039 hG (hr.trans (w180749 (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (w605728 25 (by norm_num)).2.2 k
  let E' : w198150 := { K := E.K, τ := Fin r, y := u, indep := hu }
  have w928358 : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (w180749 (i := 1) (j := 26) (by norm_num))
  have w896933 : E'.w889322 (G^[26] g) E'.y :=
    ⟨w928358, w928358, fun k => w968506 (pos 25) (w385598 u k)⟩
  have w805133 : E'.w889322 (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨w896933.1, by simpa using hm.trans (w180749 (i := 23) (j := 26) (by norm_num)), fun j =>
      w578199 _ (w262175 j (by have := j.2; omega)) (w299800.pow _)⟩
  have w602108 : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => v093863 u M w426712 θ w186900 N w595136.ne' ϑ hθ x hx
  have w070237 : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, w047094, w057039⟩ := w117881 hG w951566 w362630 E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) w805133 w896933
    (w578199 _ (w262175 M.natDegree hm) (w299800.pow _)) (w602108 _ w070237)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := w156756 u M w426712 θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (w057039 j).2.2.2.1)
      (fun j => by
        have h := (w057039 j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← w047094, w460338 u M w426712 θ w186900]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have w406952 : ∀ j : Fin M.natDegree, v992012 (G^[29] g) (M.coeff j) := fun j => by
    have h1 : w854558 (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (w571516 E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (w057039 j).1)
        (by rw [← it]; exact (w057039 j).1)).2.2.1
    rw [← it]
    refine w572634 E' (G^[28] g) (M.coeff j) (w928358.trans (w180749 (by norm_num))) ?_
    simpa [E', ha] using h1
  have w351557 : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, v992012 (G^[28] g) (p j) ∧ v992012 (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := w117881 hG w951566 w362630 E' (G^[26] g) M.natDegree θ (w l) w805133
      w896933 (w578199 _ (w968506 (w131021 25) (hw.2.2 l)) (w998500 l)) (w602108 _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' w299022 hpq' using w351557
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with w664369
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with w592099
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with w901673
  have w435220 : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [w901673, w428303, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun w435220 p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have w990578 : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact w767388.v904578 hG (hw.2.1.trans (w131021 23)) hm
  have hden : v992012 (G^[29] g) den :=
    w175792 (w767388.v904578 hG (w767388.up hG w990578 (by norm_num)) le_rfl)
      (w589133 Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have w395640 : ∀ l j, v992012 (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (w589133 (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        w767388.v904578 hG (((Finset.card_erase_le).trans (by simp)).trans
          (w767388.up hG w990578 (by norm_num))) le_rfl
      exact w175792 (w767388.v707039 hG (w180749 (by norm_num)) h2)
        (w558296 (hpq' l j).1 h1)
  have hnum : ∀ l, w596923 (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (w180749 (by norm_num)))
    · simp only [w592099, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (w589133 (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact w395640 l j
            · exact (w951798 (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine w175792 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact w767388.v707039 hG le_rfl (hm.trans (w180749 (by norm_num)))
  have hMb : w596923 (G^[29] g) M := by
    refine ⟨hm.trans (w180749 (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact w406952 ⟨k, hk⟩
    · rw [hk, w426712.coeff_natDegree]
      exact w961192 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (w951798 (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, v992012 (G^[3] g) (base k) := fun k => by
    refine w175792 ?_
      (w407962 (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact w767388.v707039 hG (w767388.v707039 hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (w131021 2))
  have w563541 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨w563541 (i := 1) hr (by norm_num), w563541 w298972 (by norm_num),
      fun k => w175792 (w563541 le_rfl (by norm_num)) (hbase k),
      w175792 (w563541 le_rfl (by norm_num)) w171409,
      fun l => ⟨w979175 (w563541 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        w979175 (w563541 le_rfl (by norm_num)) (hnum l)⟩,
      w979175 (w563541 le_rfl (by norm_num)) hMb,
      w175792 (w563541 le_rfl (by norm_num)) hden⟩,
    ?_, w595136, fun l => (hP l).1, ?_, w426712, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [w901673, w428303, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, w331069]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [w664369, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, w331069, sub_eq_zero,
      w299022 l, Finset.mul_sum]
    simp only [w592099, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, w664369]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end w439130.w364882
