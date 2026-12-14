module
public import P.M98452
public import P.M87691
public import P.M67834
public import P.M92748
public import P.M05796
public import P.M47365

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w227720
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w808741 (hω : w.w231743 sc.ω) (w251034 : w.w809109 ≤ sc.T) {x x' : w.W.M.F} {R' B' e' η ε : ℝ}
    (hx : w.v090508 x sc.G sc.G (sc.e / sc.T ^ 2)) (hx' : w.v090508 x' R' B' e') (hR' : R' ≤ 5 * sc.G)
    (hB' : B' ≤ 100 * sc.G ^ 5 / sc.e) (w681963 : e' ≤ sc.e / sc.T) (hε : ε ≤ 1 / 2)
    (h : sc.ω.w953472 ε fun P => dist (w.v040221 P x) (w.v040221 P x') ≤ η) :
    dist x x' ≤ η + 10 * sc.e := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he0 := sc.w126749
  have hG : 100 ≤ sc.G := hT.trans w743664
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hK : 0 < sc.e ^ 2 / (8 * (6 * sc.G)) := by positivity
  have w297803 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e := le_div_self (by positivity) he0 (by linarith)
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have w531659 := w122069.w745615 (d := (Fintype.card w.D : ℝ)) (cl := w.w809109) (B₁ := sc.G) (B₂ := B')
    (Λ := sc.ω.Λ) hG he0 he1 (by linarith) (by linarith) (by linarith) w297803 hB' sc.w659948
  have hε' : ε + (Fintype.card w.D : ℝ) * (sc.G + B' + w.w809109 * (6 * sc.G) * (2 * (6 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (8 * (6 * sc.G)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.w761885 hx hx' he0 (by linarith) (by linarith) hK sc.ω hω h hε'
  have hsq : Real.sqrt (8 * (6 * sc.G) * (sc.e ^ 2 / (8 * (6 * sc.G)))) = sc.e := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (6 * sc.G) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he0.le
  rw [hsq] at hd
  have w857782 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) hT
  have w944431 : sc.e / sc.T ^ 2 ≤ sc.e / 100 := div_le_div_of_nonneg_left he0.le (by norm_num) (by nlinarith)
  linarith

theorem w673125 {m : ℕ} {a : w354910 L} (ha : w733139 w sc c B m a) : ∀ τ, w849085 m (a τ) := by
  obtain ⟨-, -, g, -, -, w408410⟩ := ha
  exact fun τ => (w408410 τ).1

theorem w785308 {P : Nat.Primes} {n : ℕ} {E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)}
    {V : Unit → w131897 → 𝓞 L} (h : w.w356504 P n (sc.τ / 4) E V) : w.w356504 P n sc.τ E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith [sc.w282656])⟩

open Classical in
theorem w299896 {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (ha' : w733139 w sc c B m a') (w824370 : w733139 w sc c B m (a + a')) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q}
    (hX : w369767 X) : dist (R.w293067 (a + a') q X) (R.w293067 a q X ⊞₂ R.w293067 a' q X) ≤ 15 * sc.e := by
  obtain ⟨w251034, hIn, hn⟩ := w774467.v075138 ha
  obtain ⟨-, -, M0⟩ := w774467.w777609 R w824370 hq hX
  obtain ⟨hy0, -, w064955⟩ := w774467.w777609 R ha hq hX
  obtain ⟨w049452, -, M2⟩ := w774467.w777609 R ha' hq hX
  rw [hn] at M0 w064955 M2
  obtain ⟨hA, hC⟩ := w841114.w395375 sc hIn w251034 hy0 w049452 (R.approx X ha hq hX) (R.approx X ha' hq hX)
  have he0 := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (one_div_le_one_div_of_le (by norm_num) sc.w487912)
  have hM := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω M0 w064955) M2) hC
  have w036682 : sc.ω.w953472 (1 / 10 + 1 / 10 + 1 / 10 + sc.e) fun P =>
      dist (w.v040221 P (R.w293067 (a + a') q X)) (w.v040221 P (R.w293067 a q X ⊞₂ R.w293067 a' q X)) ≤ 5 * sc.e := by
    refine v052466.w953472.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩
    obtain ⟨E, hE⟩ := w774467.w763269 hc w824370 hq hX P hP
    have w745764 := w785308 (sc := sc) hE
    have e0 : dist (w.v040221 P (R.w293067 (a + a') q X))
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m ((a + a') p.2) (E p)) ≤ sc.e := d0 E w745764
    have e1 : dist (w.v040221 P (R.w293067 a q X))
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p)) ≤ sc.e := d1 E w745764
    have e2 : dist (w.v040221 P (R.w293067 a' q X))
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a' p.2) (E p)) ≤ sc.e := d2 E w745764
    have hCA := w985645.w358247 (w := w) P (w673125 ha) (w673125 ha') E (by convert hE.1)
    replace e0 : dist (w.v040221 P (R.w293067 (a + a') q X))
        ((w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p)) ⊞₂
          (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a' p.2) (E p))) ≤ sc.e :=
      (congrArg (dist (w.v040221 P (R.w293067 (a + a') q X))) hCA.symm).trans_le e0
    have w824796 := w933315 (w.v040221 P (R.w293067 a q X)) (w.v040221 P (R.w293067 a' q X))
      (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p))
      (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a' p.2) (E p))
    have t1 := dist_triangle (w.v040221 P (R.w293067 (a + a') q X))
      ((w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p)) ⊞₂
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a' p.2) (E p)))
      (w.v040221 P (R.w293067 a q X) ⊞₂ w.v040221 P (R.w293067 a' q X))
    have t2 := dist_triangle (w.v040221 P (R.w293067 (a + a') q X)) (w.v040221 P (R.w293067 a q X) ⊞₂ w.v040221 P (R.w293067 a' q X))
      (w.v040221 P (R.w293067 a q X ⊞₂ R.w293067 a' q X))
    rw [dist_comm] at w824796 d3
    linarith
  have := w808741 hIn w251034 (R.approx X w824370 hq hX) hA le_rfl le_rfl le_rfl (by linarith) w036682
  linarith

open Classical in
theorem w295411 {m q : ℕ} [NeZero q] {a : w354910 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c)
    (ha : w733139 w sc c B m a) (w372949 : w733139 w sc c B m (κ • a)) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q}
    (hX : w369767 X) : dist (R.w293067 (κ • a) q X) (κ • R.w293067 a q X) ≤ 12 * sc.e := by
  obtain ⟨w251034, hIn, hn⟩ := w774467.v075138 ha
  obtain ⟨-, -, M0⟩ := w774467.w777609 R w372949 hq hX
  obtain ⟨-, -, w064955⟩ := w774467.w777609 R ha hq hX
  rw [hn] at M0 w064955
  have hT := sc.w487912
  have he0 := sc.w126749
  have hG : 100 ≤ sc.G := hT.trans sc.w935568
  have hA := w883580.Field.v690086.w178017.w933880 w (R.approx X ha hq hX) hκ (by linarith)
  have hM := v052466.w953472.v873474 sc.ω M0 w064955
  have w036682 : sc.ω.w953472 (1 / 10 + 1 / 10) fun P =>
      dist (w.v040221 P (R.w293067 (κ • a) q X)) (w.v040221 P (κ • R.w293067 a q X)) ≤ 2 * sc.e := by
    refine v052466.w953472.mono sc.ω hM le_rfl ?_
    rintro P hP ⟨d0, d1⟩
    obtain ⟨E, hE⟩ := w774467.w763269 hc ha hq hX P hP
    have w745764 := w785308 (sc := sc) hE
    have e0 : dist (w.v040221 P (R.w293067 (κ • a) q X))
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m ((κ • a) p.2) (E p)) ≤ sc.e := d0 E w745764
    have e1 : dist (w.v040221 P (R.w293067 a q X))
        (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p)) ≤ sc.e := d1 E w745764
    have hCS := w122069.w885302 w P (w673125 ha) κ E (by convert hE.1)
    replace e0 : dist (w.v040221 P (R.w293067 (κ • a) q X))
        (κ • w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p)) ≤ sc.e :=
      (congrArg (dist (w.v040221 P (R.w293067 (κ • a) q X))) hCS.symm).trans_le e0
    rw [w883580.Field.v690086.w178017.w048352]
    have w791086 : dist (κ • w.v040221 P (R.w293067 a q X))
        (κ • w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p)) ≤ sc.e := by
      refine (le_of_eq (w357961.w903466.v039638 κ _ _)).trans ?_
      have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
      exact (mul_le_of_le_one_left dist_nonneg hκ').trans e1
    exact (dist_triangle _ (κ • w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a p.2) (E p))
      _).trans ((add_le_add e0 ((dist_comm _ _).trans_le w791086)).trans (by linarith))
  have w706548 : sc.e / sc.T ^ 2 ≤ sc.e / sc.T := div_le_div_of_nonneg_left he0.le (by linarith) (by nlinarith)
  have w297803 : sc.G ≤ 100 * sc.G ^ 5 / sc.e := by
    have h1 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : sc.G ^ 5 ≤ sc.G ^ 5 / sc.e :=
      le_div_self (by positivity) he0 (sc.w174030.trans (by rw [div_le_one (by linarith)]; linarith))
    have h3 : 100 * sc.G ^ 5 / sc.e = 100 * (sc.G ^ 5 / sc.e) := by ring
    rw [h3]
    nlinarith
  have := w808741 hIn w251034 (R.approx X w372949 hq hX) hA (by linarith) w297803 w706548 (by norm_num) w036682
  linarith

theorem w267875 {ν : Type} [DecidableEq ν] {m q : ℕ} [NeZero q] {a : ν → w354910 L} (hc : 1 ≤ c)
    (ha : ∀ i, w733139 w sc c B m (a i)) (w998640 : ∀ s : Finset ν, w733139 w sc c B m (∑ i ∈ s, a i))
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) (l : List ν) (hl : l.Nodup) :
    dist (R.w293067 (l.map a).sum q X) ((l.map fun i => R.w293067 (a i) q X).foldr (· ⊞₂ ·) 0) ≤
      15 * sc.e * l.length := by
  induction l with
  | nil => simp [R.zero q X]
  | cons i l ih =>
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have hS : w733139 w sc c B m (l.map a).sum := by
      have h := w998640 l.toFinset
      rwa [List.sum_toFinset _ hl'] at h
    have hiS : w733139 w sc c B m (a i + (l.map a).sum) := by
      have h := w998640 (i :: l).toFinset
      rwa [List.sum_toFinset _ hl, List.map_cons, List.sum_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
    have h1 := w299896 R hc (ha i) hS hiS hq hX
    have h2 := w933315 (R.w293067 (a i) q X) (R.w293067 (l.map a).sum q X) (R.w293067 (a i) q X)
      ((l.map fun i => R.w293067 (a i) q X).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at h2
    have h3 := dist_triangle (R.w293067 (a i + (l.map a).sum) q X) (R.w293067 (a i) q X ⊞₂ R.w293067 (l.map a).sum q X)
      (R.w293067 (a i) q X ⊞₂ (l.map fun i => R.w293067 (a i) q X).foldr (· ⊞₂ ·) 0)
    have ih' := ih hl'
    push_cast
    linarith

theorem w830214 {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a')
    (w824370 : w733139 w sc c B m (a + a')) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 (a + a') q X) (R.w293067 a q X ⊞₂ R.w293067 a' q X) ≤ sc.e * sc.T ^ 2 := by
  have h := w299896 R hc ha ha' w824370 hq hX
  have hT := sc.w487912
  have he := sc.w126749
  have w944431 : (15 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem v638665 {m q : ℕ} [NeZero q] {a : w354910 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (w372949 : w733139 w sc c B m (κ • a)) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 (κ • a) q X) (κ • R.w293067 a q X) ≤ sc.e * sc.T ^ 2 := by
  have h := w295411 R hκ hc ha w372949 hq hX
  have hT := sc.w487912
  have he := sc.w126749
  have w944431 : (12 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith

theorem w684553 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → w354910 L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, w733139 w sc c B m (a i)) (hs : w733139 w sc c B m (∑ i, a i))
    (w998640 : ∀ s : Finset ν, w733139 w sc c B m (∑ i ∈ s, a i))
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 (∑ i, a i) q X) (w381257 Finset.univ fun i => R.w293067 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h := w267875 R hc ha w998640 hq hX (Finset.univ : Finset ν).toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  have hb : (w381257 Finset.univ fun i => R.w293067 (a i) q X) =
      (((Finset.univ : Finset ν).toList.map fun i => R.w293067 (a i) q X).foldr (· ⊞₂ ·) 0) := rfl
  rw [hb]
  have hT := sc.w487912
  have he := sc.w126749
  have h1 : 15 * sc.e * (Fintype.card ν : ℝ) ≤ 15 * sc.e * sc.T := mul_le_mul_of_nonneg_left hν (by positivity)
  have hp : 0 ≤ sc.e * sc.T := by positivity
  have h2 : 15 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (15 : ℝ) ≤ sc.T by linarith) hp
    nlinarith
  refine h.trans ?_
  linarith

end w920300.v476373.w227720
