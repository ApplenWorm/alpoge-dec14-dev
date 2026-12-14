module
public import P.M04412
public import P.M35996
public import P.M67324
public import P.M24940
public import P.M41555

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 Polynomial w439130.V.v748001

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem w796526 (hL : w800262) {c c' : ℝ} {a : WittVector p S} (h : w130144 p K n x c a)
    (hc : c ≤ c') : w130144 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem w138514 (hL : w800262) {c c' : ℕ} {a : WittVector p S} (h : w130144 p K n x c a)
    (hc : c ≤ c') : w130144 p K n x c' a :=
  w796526 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem w390933 (c : ℝ) : w130144 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem w364706 (hL : w800262) (l : η) : w130144 p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem w975627 (hL : w800262) (c : ℕ) (m : ℤ) : w130144 p K n x c (m : WittVector p S) :=
  w796526 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem w169499 (hL : w800262) {c : ℕ} {a b : WittVector p S} (ha : w130144 p K n x c a)
    (hb : w130144 p K n x c b) : w130144 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem w137287 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a) :
    w130144 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem w385127 (hL : w800262) {c c' : ℕ} {a b : WittVector p S} (ha : w130144 p K n x c a)
    (hb : w130144 p K n x c' b) : w130144 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem w475776 (hL : w800262) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, w130144 p K n x c (f i)) : w130144 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w130144 p K n x c) (fun _ _ => w169499 hL) (w390933 _) h

private theorem w718207 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a) (m : ℕ) :
    w130144 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using w975627 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w385127 hL ih ha

private theorem w600776 (hL : w800262) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, w130144 p K n x c (q.coeff m)) (hθ : w130144 p K n x c θ) (hD : q.natDegree ≤ D) :
    w130144 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine w475776 hL _ _ fun m hm => w138514 hL (w385127 hL (hq m) (w718207 hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem w181832 {c : ℝ} {a : WittVector p S} (h : w130144 p K n x c a) :
    w130144 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem v439193 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem w121427 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← v439193, map_pow, v439193]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev v930599 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem v479433 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem w911683 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [v479433, v479433, h]

private theorem w029779 (i : Fin N) (a : WittVector p Ω) : proj i (v930599 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem w060613 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem w269025 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map v930599).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (v930599 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (w029779 i)
  rw [this, Polynomial.map_id]

private theorem w740937 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← v439193 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← v439193 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem w984336 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), v930599 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← v439193, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, v439193, v439193, WittVector.map_coeff]
  rfl

end Roots

private theorem w927135 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring


private def w644346 (N c n c' : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, w130144 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    w130144 p K n x c (WittVector.teichmuller p u) → w130144 p K n x c' θ

private def w124581 (N M n k E k' : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : v129527 K fun _ : ζ => n) (y : Ω),
    (∀ i, (v668546 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ w271546 p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, v668546 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ w714333 p K n x k'

private theorem w764789 (hL : w800262) (hC : w823928) (hP : w962286) {N M n k c₂ c₄ : ℕ} (hn : 0 < n)
    (hc₂ : w644346 N 2 n c₂) (hc₄ : w644346 1 (1 + M * c₂ + M * (N + 2)) n c₄) :
    w124581 N M n k (c₄ * k + 1) ((N + 2 + 1) * (c₄ * k + 1)) := by
  unfold w644346 at hc₂ hc₄
  intro p hp K hK w344882 η ζ Ω w976298 w099806 x ε Z a R y hw hx w512847 w937202 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have w469849 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v : Fin N → Ω, v = fun i => (v668546 ε i).coeff 0 := ⟨_, rfl⟩
  have w192894 : ∀ i, v i = d i * e i := fun i => by
    simp only [w573381, hd, he, v668546, ← hg, WittVector.mul_coeff_zero]
  have w961853 : ∀ i, v i ≠ 0 := fun i => by rw [w573381]; exact hw i
  have w579870 : ∀ i, d i ≠ 0 := fun i => by
    have h := w961853 i; rw [w192894 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := w961853 i; rw [w192894 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, w407711⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, w407711]; exact mul_inv_cancel₀ (w961853 i)
  have w639332 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, w130144 p K n F ((1 : ℕ) : ℝ) (v930599 (x l))) → ∀ m, w130144 p K n F ((1 : ℕ) : ℝ) ((g.map v930599).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [w469849] at h
      rw [hm, h1, map_one]
      simpa using w975627 (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (w469849 ▸ hm), map_zero]; exact w390933 _
  have w061791 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, w130144 p K n F ((1 : ℕ) : ℝ) (v930599 (x l))) →
        ∀ m, w130144 p K n F ((1 : ℕ) : ℝ) (((derivative g).map v930599).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : w130144 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using w975627 (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using w385127 hL (w639332 F hF (m + 1)) h1
  have w398680 : (g.map (v930599 (N := N))).natDegree ≤ N := natDegree_map_le.trans w469849.le
  have w490760 : ((derivative g).map (v930599 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [w469849]; exact Nat.sub_le N 1))
  have w875704 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      w130144 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) → (∀ l, w130144 p K n F ((1 : ℕ) : ℝ) (v930599 (x l))) →
        w130144 p K n F ((N + 1) * 1 : ℕ) (((derivative g).map v930599).eval (WittVector.teichmuller p e)) :=
    fun F w681963 hF => w600776 hL _ _ (w061791 F hF) w681963 w490760
  have w513159 : (((derivative g).map v930599).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [v479433, w269025]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact w740937 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map v930599).eval (WittVector.teichmuller p e) * WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, w513159, WittVector.teichmuller_coeff_zero]
    funext i; exact (w192894 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => v930599 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have w205695 : w130144 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := w364706 hL none
  have w407510 : ∀ l, w130144 p K n F₁ ((1 : ℕ) : ℝ) (v930599 (x l)) := fun l => w364706 hL (some l)
  have w625527 : w130144 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := w364706 hL none
  have w904231 : w130144 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := w364706 hL (some none)
  have w617317 : ∀ l, w130144 p K n F₂ ((1 : ℕ) : ℝ) (v930599 (x l)) := fun l => w364706 hL (some (some l))
  have hv₁ : w130144 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := w181832 (w385127 hL (w875704 F₁ w205695 w407510) w205695)
    rw [hΛ] at h
    exact w138514 hL h (by omega)
  set w813652 := ((derivative g).map v930599).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with w704681
  have hI : w130144 p K n F₂ ((N + 2 : ℕ) : ℝ) w813652 :=
    w138514 hL (w385127 hL (w875704 F₂ w904231 w617317) w625527) (by omega)
  have hI0 : w813652.coeff 0 = fun i => (e i)⁻¹ := by
    rw [w704681, WittVector.mul_coeff_zero, w513159, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, w407711]
    rw [w192894 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (w579870 i), one_mul]
  set w431737 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with w301124
  have hε0 : w431737.coeff 0 = e := by rw [w301124, WittVector.coeff_mk, he]
  have w998105 : (((derivative g).map v930599).eval w431737).coeff 0 = d := funext fun i => by
    rw [v479433, w269025, w301124, w060613, hd]
  have w168476 : w130144 p K n F₂ c₂ w431737 := by
    refine hc₂ p K _ _ F₂ (g.map v930599) w431737 (e * u₀) w398680
      (fun m => w138514 hL (w639332 F₂ w617317 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine w911683 fun i => ?_
      rw [w269025, w301124, w060613, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, w998105]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, w407711]
      rw [w192894 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (w579870 i)]
    · rw [hε0]; exact w138514 hL w904231 (by norm_num)
    · rw [map_mul]; exact w138514 hL (w385127 hL w904231 w625527) (by norm_num)
  set w603599 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with w088749
  have w019127 : ∀ w, (∑ j : Fin (M + 1), v930599 (x (a w j)) * w813652 ^ (j : ℕ)).coeff 0 = (w603599 w).coeff 0 := fun w => by
    funext i
    rw [w984336, hI0]
    simp only [w088749, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (w512847 i w)
    simp only [map_mul, map_pow, map_sum, v439193] at hz
    exact w927135 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, w130144 p K n F₂ c₄ (w603599 w) := fun w => by
    have hA : w130144 p K n F₂ (M * c₂ : ℕ) (w431737 ^ M) := w718207 hL w168476 M
    have hB : w130144 p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), v930599 (x (a w j)) * w431737 ^ (M - j))) :=
      w137287 hL (w475776 hL _ _ fun j _ => w138514 hL
        (w385127 hL (w617317 _) (w718207 hL w168476 (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : w130144 p K n F₂ (1 + M * (N + 2) : ℕ) (∑ j : Fin (M + 1), v930599 (x (a w j)) * w813652 ^ (j : ℕ)) :=
      w475776 hL _ _ fun j _ => w138514 hL (w385127 hL (w617317 _) (w718207 hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (w431737 ^ M) * X + C (-(∑ j : Fin (M + 1), v930599 (x (a w j)) * w431737 ^ (M - j))))
      (w603599 w) ((w813652 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine w169499 hL ?_ ?_
      · split_ifs
        · exact w138514 hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact w390933 _
      · split_ifs
        · exact w138514 hL hB (Nat.le_add_right _ _)
        · exact w390933 _
    · refine w911683 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, w301124, w088749, w060613, w029779]
      rw [w512847 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [w121427, w121427, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← w019127 w]
      exact w138514 hL (w181832 hΨ) (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact w138514 hL (w181832 (w718207 hL hI M)) (Nat.le_add_left _ _)
  have w550728 : ev K (fun _ : ζ => n) w603599 R = fun _ => y := funext fun i => by
    show Pi.evalAlgHom K (fun _ => Ω) i (ev K _ w603599 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ w714333 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ w603599 c₄ k hZc (Submodule.mem_map_of_mem w937202)
    rw [AlgHom.toLinearMap_apply, w550728] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have w005232 := hC p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have w121161 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, v439193]
  have hfin := hP p K n N η Ω x e _ hn w121161 _ w005232
  have h1 : (∑ i, v668546 ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← v439193, map_sum]; simp only [map_pow, v439193, w573381]
  have key : (∑ i, v668546 ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin

theorem w992722 : w591479 := by
  intro G G' hG hR N M n k hn
  obtain ⟨c₂, hc₂, h₂⟩ := hR N 2 n
  obtain ⟨c₄, hc₄, h₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), ?_, Nat.succ_pos _,
    w764789 w953084 w135057 w459808 hn h₂ h₄⟩
  have g := hG.1
  have hb := fun i => g.w877084 i (N + M + n + k)
  have h₁ : N + 2 + n ≤ G^[1] (N + M + n + k) := by have := hb 2; have := g.w188650 (N + M + n + k); simp; omega
  have hM : M ≤ G^[2] (N + M + n + k) := by have := hb 2; omega
  have hN : N + 2 ≤ G^[2] (N + M + n + k) := by have := hb 2; omega
  have w398000 : c₂ ≤ G^[2] (N + M + n + k) := hc₂.trans (g.v073861 h₁)
  have hA : 1 + M * c₂ ≤ G^[4] (N + M + n + k) := g.v707039 (by have := hb 3; omega) (g.v904578 hM w398000)
  have hB : 1 + M * c₂ + M * (N + 2) ≤ G^[5] (N + M + n + k) := g.v707039 hA (g.up (g.v904578 hM hN) (by norm_num))
  have hD : 1 + (1 + M * c₂ + M * (N + 2)) + n ≤ G^[7] (N + M + n + k) :=
    g.v707039 (g.v707039 (by have := hb 5; omega) hB) (by have := hb 6; omega)
  have w060483 : c₄ ≤ G^[8] (N + M + n + k) := hc₄.trans (g.v073861 hD)
  have hE : c₄ * k + 1 ≤ G^[10] (N + M + n + k) :=
    g.v707039 (g.v904578 w060483 (by have := hb 8; omega)) (by have := hb 9; omega)
  have hF : (N + 4) * (c₄ * k + 1) ≤ G^[11] (N + M + n + k) := g.v904578 (by have := hb 10; omega) hE
  have heq : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) = (N + 4) * (c₄ * k + 1) := by ring
  rw [heq]
  exact hG.le hF (by norm_num)

end w439130.V.w618655.v477383
