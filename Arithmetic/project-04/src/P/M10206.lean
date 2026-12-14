import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField w439130.V.w618655

section Values
variable {K E : Type} [Field K] [Field E] (z : w267866 K E)

private lemma w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [w267866.val, h]

private lemma v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]; exact map_zero z.φ

private lemma v939105 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [w557432 z h, w557432 z h', w557432 z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma v855644 {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [w557432 z h, w557432 z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma v122144 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← v939105 z h h', mul_inv_cancel₀ h0, w557432 z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma v722519 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨w573381, -⟩ := v122144 z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, v855644 z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← w573381]
    exact ⟨z.A.pow_mem h' _, v855644 z h' _⟩

private lemma w921950 {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have w107972 : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => w557432 z (hw i)
  rw [w107972, ← MvPolynomial.comp_aeval_apply, w557432 z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma w104209 {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (w951798 _ Unit g g' H H).1 hg hb, hx⟩


private def w523590.w328027 {n : ℕ} (X : w523590 n) : w198150 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma w713741 (hG : w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma w383997 (hG : w767388 G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (w713741 hG _).le

private lemma w572658 (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (w383997 h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ Unit g g' P P).1 h hP

private lemma w200798 (g : ℕ) : v992012 g (C 1 : MvPolynomial σ ℤ) :=
  (w951798 σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ Unit 1 1 0 0).2.2.1 i

private lemma w766518 (i : σ) (k : ℕ) : v992012 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (w721313 i) k

private lemma w248387 {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : v992012 g P) (hP' : v992012 g' P') :
    v992012 (g + g') (P * P') :=
  (w951798 σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section w991617
variable {G : ℕ → ℕ} {n : ℕ} (X : w523590 n)

private lemma w228898 (hR : v074912.v801307 G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, w854558 g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : v992012 g P) (hP' : v992012 g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : w854558 (G g) X.τ y :=
  (hR X.w328027 g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma w794293 (hA : v074912.w353828 G) {g : ℕ} {y : X.K} (hy : w854558 g X.τ y) :
    w854558 (G g) X.τ y⁻¹ :=
  (hA X.w328027 g y y hy hy).2.2.2.1

private lemma w345862 (hR : v074912.v801307 G) {g : ℕ} {a u : X.K} (ha : w854558 g X.τ a)
    (hu : w854558 g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    w854558 (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, w854558 g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine w228898 X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (w586498 (by simp at hk; omega) (w248387 (w766518 0 k) (w721313 1))) (w200798 g)
      (by simp) ?_
    simp
  · refine w228898 X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (w586498 (by omega) (w721313 1))
      (w586498 (by simp at hk; omega) (w766518 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end w991617

private lemma w255585 {K E : Type} [Field K] [Field E] (Q : System) (z : w267866 K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.v563462 a⁻¹ u i ∈ z.A ∧ z.val (Q.v563462 a⁻¹ u i) = Q.v563462 (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, w573381⟩ := v722519 z ha ha' ha0 (-Q.wt i)
  have he : Q.v563462 a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.v563462, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [v939105 z hm (hu i), w573381]
  simp [System.v563462, inv_zpow']

theorem w357978 : w216165 := by
  intro hML G G' w922230 w862524 _ w885552 s
  obtain ⟨hA, hR, -⟩ := w862524
  have hG : w767388 G := w922230.1
  refine ⟨G s, (w713741 hG s).le, w572658 w922230 (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ w743911 w123472 hs₂ w029106 w596599 hgen w694793 hp
  have w576649 := w743911
  obtain ⟨hQs, hSp, w285604, w897961⟩ := w576649
  have hxs : ∀ q, w854558 s X.τ (x q) := (w897961 _ (hQ.point X.K x w285604.1).1).1.2
  have w977062 : s ≤ s₂ := by have := w713741 hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → w854558 g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (w968506 (w572658 w922230 hg hk) hy)
  have w391614 : G s ≤ G^[1] s₂ := hG.1 w977062
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have w462571 : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have w292343 : ∀ a, w854558 s X.τ a → w854558 (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, w854558 ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact w968506 (by nlinarith) (hxs p)
      · exact w968506 (by nlinarith) ha
      · exact w968506 (by nlinarith) w596599
    have hb := w228898 X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (w586498 (by nlinarith) (w248387 (w248387 (w766518 0 _) (w766518 1 j)) (w721313 2)))
      (w200798 _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [w462571, pow_mul])
    exact w968506 (w572658 w922230 (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have w055743 : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) w029106
  have w463900 : ∀ (w691979 : AbsoluteValue E ℝ) (w : w877358 E), (∀ y, w691979 y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, w854558 s X.τ a ∧ Q.w652623 (z.val ∘ x) w691979 (z.val a) ∧
        X.w588642 X.w611105 z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro w691979 w hw
    obtain ⟨a, r, c, ha0, w994966, hcs, w124874, hc, hbelow, w476996, w808970, hroots⟩ :=
      w885552 s n Q X x ℝ (fun y => w691979 (z.val y)) hQ w743911
    have ham : a ∈ z.A := hmem (k := 0) w977062 (by norm_num) w994966
    have w677414 : a⁻¹ ∈ z.A := hmem w391614 (by norm_num) (w794293 X hA w994966)
    have w089848 : z.val a ≠ 0 := (v122144 z ham w677414 ha0).2
    have w672386 : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) w977062 (by norm_num) (hcs.2 i)
    have w230230 : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem w391614 (by norm_num) (w794293 X hA (hcs.2 i))
    have w034401 : ∀ i, a / c i ∈ z.A := fun i => hmem w391614 (by norm_num) (w124874.2 i)
    have w641069 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (v122144 z (w672386 i) (w230230 i) (hc i).1).2
      rw [eq_div_iff hvc, ← v939105 z (w034401 i) (w672386 i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, w994966, ⟨w089848, (w476996.1, z.val ∘ w476996.2), by rw [w694793]; exact ⟨w476996, w808970, rfl⟩, ?_⟩, w055743 a ha0,
      w292343 a w994966, r, fun i => a / c i, ⟨w124874.1.trans (w572658 w922230 w391614 (by norm_num)),
        fun i => w968506 (w572658 w922230 w391614 (by norm_num)) (w124874.2 i)⟩, ?_,
      (w123472 p a ha0 hp (w968506 (w713741 hG s).le w994966)).1 r (fun i => a / c i) w124874 hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', w297813, w716863, w720833⟩
      · simp only [Function.comp_apply, h0, v767216, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have w675974 : a' ∈ z.A := hmem (k := 0) w977062 (by norm_num) w297813
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at w716863 ⊢
        show w691979 (z.val (w476996.2 q)) ≤ _
        rw [← w716863, zpow_natCast, zpow_natCast, v855644 z w675974, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) w720833 _
    · intro i
      apply hw
      rw [w641069 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.w966096 F (z.val ∘ x) v → ∃ a, w854558 s X.τ a ∧
      Q.w652623 (z.val ∘ x) v.1 (z.val a) ∧ X.w419391 z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v w573381
    obtain ⟨w011396, w525928, q, hq, w904699, w926297⟩ := w573381
    rw [w694793] at w525928
    obtain ⟨w476996, w808970, rfl⟩ := w525928
    obtain ⟨⟨w679712, w637556⟩, hroots⟩ := w897961 w476996 w808970
    obtain ⟨a, w994966, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have w135205 : z.val (w476996.2 q) ≠ 0 := w904699
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact w135205 (by rw [hae, v767216])
    have ham : a ∈ z.A := hmem (k := 0) w977062 (by norm_num) w994966
    have w677414 : a⁻¹ ∈ z.A := hmem w391614 (by norm_num) (w794293 X hA w994966)
    have w089848 : z.val a ≠ 0 := (v122144 z ham w677414 ha0).2
    have w270154 : ∀ i, w476996.2 i ∈ z.A := fun i => hmem (k := 0) w977062 (by norm_num) (w637556 i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) w977062 (by norm_num) (hxs i)
    have w788820 : z.val a ^ Q.wt q = z.val (w476996.2 q) := by
      rw [← (v722519 z ham w677414 ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, w789555⟩ := w926297 (z.val a) w788820
    have w240261 : ∀ i, (Q.v563462 a⁻¹ w476996.2 i) ∈ z.A ∧ z.val (Q.v563462 a⁻¹ w476996.2 i) = Q.v563462 (z.val a)⁻¹ (z.val ∘ w476996.2) i :=
      w255585 Q z ham w677414 ha0 w270154
    have hsx : ∀ i, (Q.v563462 a⁻¹ x i) ∈ z.A ∧ z.val (Q.v563462 a⁻¹ x i) = Q.v563462 (z.val a)⁻¹ (z.val ∘ x) i :=
      w255585 Q z ham w677414 ha0 hxm
    have hvs : z.val ∘ Q.v563462 a⁻¹ w476996.2 = Q.v563462 (z.val a)⁻¹ (z.val ∘ w476996.2) := funext fun i => (w240261 i).2
    obtain ⟨hdm, w672845⟩ := w921950 z (Q.v563462 a⁻¹ w476996.2) (fun i => (w240261 i).1) (Q.δ w476996.1 l)
    rw [hvs] at w672845
    have w579870 : aeval (Q.v563462 a⁻¹ w476996.2) (Q.δ w476996.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.v563462 a⁻¹ w476996.2) (Q.δ w476996.1 l))) = 1 := by rw [w672845]; exact hl
      rw [h, v767216, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have w269974 : ∀ (u : Fin Q.N → X.K), (∀ i, w854558 s X.τ (u i)) → ∀ i,
        w854558 (G (s + 1)) X.τ (Q.v563462 a⁻¹ u i) := by
      intro u hu i
      have h := w345862 X hR (w968506 (Nat.le_succ s) w994966) (w968506 (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.v563462, inv_zpow'] using h
    have hd := w228898 X hR (Q.v563462 a⁻¹ w476996.2) (w269974 _ w637556) (Q.δ w476996.1 l) (C 1)
      (w586498 ((Nat.le_succ s).trans (w713741 hG _).le) ((hQs.2 l).2 w476996.1).2) (w200798 _) (by simp)
      (y := aeval (Q.v563462 a⁻¹ w476996.2) (Q.δ w476996.1 l)) (by simp)
    have hdi := w794293 X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := w713741 hG s₂; simp; omega
    have w378092 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (w383997 hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.v563462 a⁻¹ w476996.2) (Q.δ w476996.1 l))⁻¹ ∈ z.A := hmem (w378092 3 le_rfl) (by norm_num) hdi
    have w394784 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => w572658 w922230 (w378092 k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, w731111, w451495, w984246⟩ :=
      (w123472 p a ha0 hp (w968506 (w713741 hG s).le w994966)).2 w476996 w808970 l w579870
    obtain ⟨w531758, -, -, w169984, w376653, -⟩ := hch
    have w428092 := ((hML n X).1 Y ι w531758).2.2.1
    have w841792 : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → w854558 g X.τ y' → w854558 g Y.τ y :=
      fun h hy => (w428092 _ _).1 (h ▸ hy)
    have w037104 : ∀ i, ι (x' i) = Q.v563462 a⁻¹ x i := fun i => congrFun w169984 i
    have w444155 : ∀ i, ι (z' i) = Q.v563462 a⁻¹ w476996.2 i := fun i => congrFun w376653 i
    have w746727 : ι (aeval z' (Q.δ w476996.1 l))⁻¹ = (aeval (Q.v563462 a⁻¹ w476996.2) (Q.δ w476996.1 l))⁻¹ := by
      rw [map_inv₀, w104209, w376653]
    have w729139 : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := w394784 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, w994966, ⟨w089848, (w476996.1, z.val ∘ w476996.2), by rw [w694793]; exact ⟨w476996, w808970, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', w531758, ⟨w729139, ?_⟩, w731111, ?_, w451495, ?_, w841792 w451495 (w292343 a w994966), Q.N + 1,
      Fin.cons (aeval z' (Q.δ w476996.1 l))⁻¹ z', ⟨by have := w394784 0 (by norm_num); simp at this; omega, ?_⟩, ?_, w984246⟩
    · intro p' _
      have h := hint p'
      change v (Q.v563462 (z.val a)⁻¹ (z.val ∘ w476996.2) p') ≤ 1 at h
      change v (z.val (w476996.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ w089848)
      simp only [System.v563462, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact w841792 (w037104 i) (w968506 (w394784 1 (by norm_num)) (w269974 x hxs i))
      · rw [Fin.append_right]
        exact w841792 (w444155 i) (w968506 (w394784 1 (by norm_num)) (w269974 w476996.2 w637556 i))
    · convert w789555 using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, w037104, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, w444155, (w240261 i).2]
    · intro h
      exact w055743 a ha0 (by rw [← w451495, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact w841792 w746727 (w968506 (w394784 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact w841792 (w444155 i) (w968506 (w394784 1 (by norm_num)) (w269974 w476996.2 w637556 i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ w476996.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, w746727, (v122144 z hdm hdim w579870).1, map_inv₀, w672845, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ w476996.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, w444155, (w240261 i).2]
        exact hint i
  refine ⟨fun v => w463900 v.1 (.inl v) ?_, fun v => ⟨w463900 v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end w439130.w705092.Cone
