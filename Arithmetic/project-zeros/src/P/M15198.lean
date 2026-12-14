module
public import P.M73837
import P.M78089

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)

include hA in
theorem w414779 (a : ℕ) : w647204 d n C₀ 0 a 0 := by
  filter_upwards [w580555, w705811] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.v665726 hA).mono (by linarith [ht.1]) (by simp),
    w953472.v586705 (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).v133105 ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.w006941 E hE.1, w379801.w272226, ← w225675, (w194888 p.1 0).2]
  simp [w225675]

include h₀
theorem w474631 {j a c : ℕ} (h : w647204 d n C₀ j a c) : ∀ᶠ s : Sc in v620471, ∀ 𝒮 : w889322 A n C₀ s,
    ∃ (B : w852595 s n C₀ j) (G : A.M.F), v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) := by
  filter_upwards [h, w023869 n h₀] with s hL w604799 𝒮
  set q := s.v115716 n C₀ (ex n j + 1)
  set q' := s.v115716 n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.w361384 n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(w136914 (v724479 q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [w136914, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (w604799 _ 0 (w503898 n j)) hV
  obtain ⟨I, hI⟩ := w122691 hG.fin
  obtain ⟨w688841, hX⟩ := w112164 q (insert (v558972 q' 0) I)
  obtain ⟨B, rfl, hY⟩ := w060629 (s.w361384 n C₀ _) (s.w361384 n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem w608760 : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    w076961 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (w136914 (v724479 (s.v115716 n C₀ k) l)) → w225675 G ≤ 2 := by
  filter_upwards [w759494 h₀, w348425 n h₀, w003574 n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := w953472.w284972 hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (w194888 p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).w839020 ((𝒮 p).T.G j E)).2,
    w572884 (A.w420401 p.1 G) ((𝒮 p).v133105 ((𝒮 p).T.G j E))]

include hA
theorem w972466 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (w226452 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    v721114 s q → v721114 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, v050344 (v908891 B.X B.Y) (w226452 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (w831599 B.X w) ≤ s.w109547 2 ∧
      w225675 w ≤ 3 * w225675 z + s.lam * s.t / 5 + 20 ∧ w953472 (s.w109547 1) fun p =>
        let e := 3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20
        let u := w430135 (w938979 s.v066965 s.lam) B (w226452 p)
        dist (B.g 6 • A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 B.w864864 u)) ≤ e ∧ w225675 (w962033 u) ≤ e ∧
          w225675 (w962033 (w831599 B.w864864 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := w552447 (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [w803629, hQ, w687751 1 c] with s hs hQ w513829 𝒮 q q' B z R w226452 hq hq' sq sq' hz hR fix
  unfold v721114 at sq sq'
  have ht := hs.w162176
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, w418967⟩ := hQ 𝒮 B z R _ w226452 hq hq' (by nlinarith) hz
    (by linarith [hs.v523752 k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.w941266, hs.v049081 hk, hs.v523752 k]) ?_,
    hX.trans (hs.w685472 hk), by nlinarith [hs.w885716], w418967.mono (hs.w685472 (by omega)) fun _ h => h⟩
  linarith [hs.w165315 (show c < c + C₁ + 1 by omega), hs.w165315 (show C₁ < c + C₁ + 1 by omega),
    hs.v523752 (c + C₁ + 1)]

omit hA h₀ in
theorem w378674 {p : Nat.Primes} {lam η : ℝ} (S : w379801 (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : w032032 w R) (w800729 : w681938 S.T j δ (w963006 B.w864864 (w831599 B.w864864 u)))
    (w305471 : dist (B.g 6 • A.w420401 p w) (S.v133105 (w831599 B.w864864 u)) ≤ e) :
    ∃ yo, w681938 S.T j (δ + 4 * e) yo ∧ w032032 (yo B.X) R ∧
      dist (A.w420401 p w) (S.v133105 (yo B.X)) ≤ e := by
  set v := w831599 B.w864864 u
  have w813530 : v050344 B.w864864 v := w348128 B.w864864 u
  have back : w963006 B.w864864 v B.X = (B.g 6)⁻¹ • v := by
    have := w470654 w813530 (B.g 6)⁻¹
    rwa [show w205776 (B.g 6)⁻¹ B.w864864 = B.X by rw [Box.w864864, w455801]] at this
  set r := A.w420401 p w
  have hr : r.v311397 R = r := w032032.w630759 ((w570184 p (δ := 0)).1 hw)
  have hx : dist r (S.v133105 (w963006 B.w864864 v B.X)) ≤ e := by
    rwa [back, w379801.w787094, ← dist_smul (B.g 6), smul_inv_smul]
  have w994276 : ∀ x y : (A.res p).M.F, dist (x.v311397 R) (y.v311397 R) ≤ dist x y := fun x y => by
    simpa using (w560912.w743507 R).dist_le_mul x y
  have hc : dist r (S.v133105 ((w963006 B.w864864 v B.X).v311397 R)) ≤ e := by
    rw [w379801.w380733, ← hr]
    exact (w994276 _ _).trans (hr.symm ▸ hx)
  have move : dist (w963006 B.w864864 v B.X) ((w963006 B.w864864 v B.X).v311397 R) ≤ 2 * e := by
    rw [← w379801.w739804 S, w379801.w380733]
    linarith [dist_triangle_left (S.v133105 (w963006 B.w864864 v B.X)) ((S.v133105 (w963006 B.w864864 v B.X)).v311397 R) r,
      (w379801.w380733 S R _) ▸ hc]
  have eqv : Eqv fun X : w131897 → ZMod q => (w963006 B.w864864 v X).v311397 R := fun g X hX => by
    rw [w896014, w800729.eqv g X hX]
  refine ⟨fun X => (w963006 B.w864864 v X).v311397 R, ?_, w199992 R _, hc⟩
  exact (w681938.w305471 w800729 eqv (w256805 hq _) move).mono (by linarith)

theorem v122109 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : w852595 s n C₀ j) (G : A.M.F), v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) →
    ∃ y, v750023 d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.w485201 a') ∧ w225675 y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := w933233 n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := w118736 hA h₀ 2
  obtain ⟨C₂, word⟩ := w972466 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [w803629, loc, box, word, w329168 n h₀, w348425 n h₀,
    w608760 (A := A) (n := n) h₀, w687751 1 (c + 1), w825825 (a₁ + a' + 2), w639933 1 (a' + 1)]
    with s hs loc box word small hat w266978 w513829 one w109547 𝒮 j hj B G hG
  set ε := s.w485201 (a₁ + a' + 2)
  have hl := hs.w885716
  have hq := s.w361384 n C₀ (ex n j + 1)
  have w715732 : 100 ≤ s.t := by nlinarith [hs.w772309, hs.w162176]
  have e₂ := hs.w644248 (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.w086418 a'
  have w833821 := hG.rat.smul hA s.w900349
  rw [hs.w900349, ← pow_succ'] at w833821
  obtain ⟨z, hz, nz, w744206⟩ := box B.X _ _ _ (w256805 hq _) (small _ (w222813 n j)) w833821
    (by nlinarith [hs.w941266, hs.w162176]) (by linarith)
  rw [w889675, hs.w900349] at nz
  have w043592 := w266978 𝒮 j hj.le _ B.w369714 ε G (w503898 n j)
    (by linarith [hs.w952470 (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose w226452 fix w580334 w288867 using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, w194650, ny, ry⟩ := word 𝒮 B z _ w226452 hq (s.w361384 n C₀ _) (small _ (w222813 n j))
    (small _ ((Nat.le_succ _).trans (w222813 n j)))
    (hz.mono le_rfl (hs.w720961 (by omega) (by omega)))
    (by nlinarith [hs.w941266, hs.w641148, hs.w162176]) fix
  refine ⟨y, ⟨hy, w194650, ((w744206.v873474 hG.lift).v873474 ry).mono (by linarith [hs.w317451 (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.w641148]⟩
  obtain ⟨⟨w123374, lift⟩, w320970, w957706, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.w369714 (w503898 n j) p
  have w833574 : dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) ≤ 4 * (ε * s.lam) := by
    have a := w580334 p E hE
    rw [← (𝒮 p).w739804, w661912, w379801.w046540, w379801.w460046, w379801.w460046,
      w379801.w740514 _ (w256805 hq _).1, dist_comm] at a
    have b := w933315 (A.w420401 p.1 (s.w900349 • G)) (s.w900349 • w851296 (A.res p.1) B.X)
      (s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E)) (s.w900349 • w851296 (A.res p.1) B.X)
    rw [dist_self, v746865.w817772, w903466.v039638, hs.w900349, ← v746865.w817772] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.w420401 p.1 z) (A.w420401 p.1 (s.w900349 • G) ⊞₂ s.w900349 • w851296 (A.res p.1) B.X)
      (s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E) ⊞₂ s.w900349 • w851296 (A.res p.1) B.X) ((𝒮 p).v133105 (w226452 p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.w644248 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have w678882 : w032032 y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, w343938, w738747⟩ := w378674 (𝒮 p) hq B w678882 (w288867 p (by linarith))
    (w320970.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at w343938
  exact ⟨yo, sh.mono (by linarith), w343938, by linarith⟩

end w357961.w080701.v887503
