module
public import P.M19497
public import P.M54719
public import P.M49027
public import P.M63778
public import P.M40037
public import P.M34510
public import P.M59876
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 a P) (hab : a ≤ b) :
    v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem w069882 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 a q)
    (hab : a ≤ b) : w596923 b q :=
  ⟨h.1.trans hab, fun k => w586498 (h.2 k) hab⟩

private theorem w231464 {σ : Type} (b : ℕ) : v992012 b (0 : MvPolynomial σ ℤ) := by
  simp [v992012]

private theorem w721313 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : v992012 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem w547464 {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : w786004 s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : w786004 S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, w586498 hb hsS, hz⟩

private def v758983 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem w055326 {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (v758983 f m j) := by
  unfold v758983
  split_ifs
  exacts [hf _, h0]

private theorem w091116 {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (v758983 f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [v758983]⟩

private theorem w667303 {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (v758983 f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact w055326 (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (w091116 f hnm)

private theorem w042723 {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem w185036 {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem w887866 : w899673 := by
  intro G G' hL hT w254772 g M s P w926297 hP
  have hG : w767388 G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := w926297.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have w617340 : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have w285490 : card (w935068 g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, w286148, hn₂⟩ := w254772 g M s P w926297 hP
  obtain ⟨c, hc, hcs, W, w380926, hW, D, w706330, hD⟩ := w345450 hG hT hP w926297
  obtain ⟨r, ch, hr, w437142, w967557, hch, w983528, w288976, k₁, k₂, hk₁, hk₂⟩ :=
    w885085 P n₂ w286148.2.1 w286148.2.2.2.1 hn₂ σ₀ w286148.1 w286148.2.2.1
  obtain ⟨f₀, hf₀, w733814, w501184⟩ := w017833 hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.w089393 (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.v904578 h2g h2g
  have w221389 : card (w935068 g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.v904578 h2g h2g
  have ht : card (w935068 g 2 → w935068 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.v049081 (hG.up (i := 0) w285490 (by norm_num)) w221389
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.w016201 1 s)
  have w391614 : G s + 1 ≤ G^[3] s := hG.up (hG.v707039 (i := 1) le_rfl h1) (by norm_num)
  have w873394 : 4 ^ g + card (w935068 g 2 → w935068 g M) * (G s + 1) ≤ G^[5] s :=
    hG.v707039 (hG.up h4 (by norm_num)) (hG.v904578 ht w391614)
  set B := G^[5] s with w332491
  have hsB : s ≤ B := hG.w016201 5 s
  have h2B : G^[2] s ≤ B := hG.w324033 (by norm_num) le_rfl
  have w173605 : ∀ f, v992012 B (W f) := fun f => w586498 (w380926 f).2 h2B
  have w634891 : ∀ E, v992012 B (D E) := fun E => w586498 (w706330 E).2 h2B
  have w761968 : ∀ k, v992012 B (ch k) := fun k => w586498 (w437142 k) w873394
  set f := v758983 f₀ B with w388461
  have hf : ∀ j, f j ∈ P.v714870 ∧ v992012 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.v668546 e :=
    w055326 (p := fun F => F ∈ P.v714870 ∧ v992012 B F ∧ ∃ e, F.IsWeightedHomogeneous P.v668546 e)
      ⟨Ideal.zero_mem _, w231464 B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, w586498 (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have w577065 : ∀ F ∈ P.v714870, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [w388461, w667303 f₀ h2B]
    exact w042723 h2B (w733814 F hF)
  obtain ⟨N₁, hN₁, w403555, w062432⟩ :=
    w390541 hG hT hP hsB w926297 hc W hW w173605 D hD w634891 ch hch w761968
  obtain ⟨Nf, w945698, w857454, w423081⟩ := w829783 hG hT hP hsB w926297 w286148 hc W hW w173605 D hD w634891 ch hch
    w761968 k₁ k₂ hk₁ hk₂ (w967557 k₁) (w967557 k₂)
  have w149749 : G^[7] B = G^[12] s := by rw [w332491, ← Function.iterate_add_apply]
  have w128852 : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.w324033 (by norm_num) le_rfl)
  have w001722 : G^[3] (G^[7] B) ≤ G' s := by
    rw [w149749, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, w667821, eqn, Δ, hm, w572590, w594103, w346771, w477261, hcd, w062088, w997551⟩ :=
    w617687 hG hT hP hsB le_rfl w001722 w926297 f hf w577065 hc W hW w173605 D hD w634891 ch hch w761968
      (fun f => (w380926 f).1) (fun E => (w706330 E).1) w967557
  have het := w153655 hG hT hP hsB w926297 hc W hW w173605 D hD w634891 ch hch w761968
    (fun f => (w380926 f).1) (fun E => (w706330 E).1) w967557 (G^[7] B)! w128852
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have w109726 : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have w427030 : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [w149749]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.v707039 le_rfl le_rfl
    have w428469 : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.v707039 h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le w428469 (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.v904578 (hG.w397981 s |>.trans' (by norm_num))
      (hG.up (hG.v049081 (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.v707039 ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : w275843 P :=
    { c := c, w444814 := hc, W := W, w945878 := fun f => (w380926 f).1, w341850 := hW,
      D := D, w723425 := fun E => (w706330 E).1, w686397 := hD,
      r := r, ch := ch, w598866 := w967557, w042816 := hch, w947816 := w983528, w341480 := w288976,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, w667821 := w667821, eqn := eqn, Δ := Δ, w399424 := w572590, w720922 := w594103, w245440 := w346771,
      span := w477261, w960721 := hcd, w039656 := w062088, etale := het,
      N₁ := N₁, w246749 := hN₁, w301045 := w062432, Nf := Nf, w018648 := w945698, fibre := w423081 }
  have hd : d.v686540 (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.v707039 (i := 0) hs w617340) (by norm_num)
    · have heq : (Sum.elim (fun l => w415910 g (P.w763552 l)) (w918602 g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => w415910 g (P.w763552 l)) (w907575 M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact w547464 hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact w185036 dvd_rfl (w403555.trans w128852) (w857454.trans w128852) w427030
    · exact ⟨fun f => w586498 (w380926 f).2 w109726, fun E => w586498 (w706330 E).2 w109726,
        fun k => w586498 (w437142 k) (w873394.trans (hL.le (i := 5) le_rfl (by norm_num))),
        w721313 (le_trans (by omega) hsS) _⟩
    · refine ⟨v758983 f (G' s), w055326 (p := fun F => F ∈ P.v714870 ∧ v992012 (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.v668546 e)
          ⟨Ideal.zero_mem _, w231464 _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, w586498 (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [w667303 f hBS]
        exact w042723 hBS (w577065 F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := w501184 y
        refine ⟨q, hq, w069882 hqb w109726, ?_⟩
        rw [w667303 f hBS, w388461, w667303 f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨w660186, n, Δ', hn, hΔ, hb, w557112, w217862⟩ := w997551 α
        exact ⟨fun i => w091116 f hBS (w660186 i), n, Δ', hn, hΔ, hb, w557112,
          w055326 (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) w217862⟩
  exact w275843.w976143 d hd w926297

end w439130.w611278.w808686
