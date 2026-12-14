module

public import P.M27192
import P.M14570
import P.M00348
import P.M40697

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w565168

private theorem w941522 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem w643535 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J)
    (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam s.v066965) (L : w326873 W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
    ∃ χ : w560912 L.S, w032032 χ (s.lam ^ 2) ∧ L.w991640 χ ≠ ∞ ∧ (L.w991640 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.w649606 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (v642264 E₁ E₂ i) ⊞₂ w999028 s.v066965 s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [w751384 n C₀, w861565 2 2, w580555, w123383] with s w409173 hl hpos w054873
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, w326185, w308795⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have w374330 : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (w308795.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have w303567 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have w263462 : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have w736143 : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have w678882 : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(v489123 s.v066965) ≤ 1 / 10 := (Real.sqrt_le_sqrt w054873.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, w212165, w376265, w151433, w367533⟩ := w365650 L (p.1 : ℕ) (k := k) (by omega) (w941522 _ _ w374330)
    (fun i : ℤ => T.q j (v642264 E₁ E₂ i) ⊞₂ w999028 s.v066965 s.lam • T.G j E₂) R (τ := s.w109547 17) (β := 7 / 10)
    (fun i => w409173 p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using w678882.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.w924127 j hj k _ i E₁ E₂ w303567 (w941522 _ _ w374330) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.w109547 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, w212165.mono w678882, w376265, w151433.trans ?_, fun i => (w367533 i).trans (by linarith)⟩
  have := mul_le_mul w263462 (pow_le_pow_left₀ (Nat.cast_nonneg R) w736143 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem v841068 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in v620471,
    ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam s.v066965)
    (L : w326873 W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) (Y : w131897 → ZMod q')
    (E : w131897 → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : w560912 L.S), w681938 T j δ yo → w369767 X → w369767 E → Indep X (v908891 Y E) → v050344 E y →
    dist y (w999028 s.v066965 s.lam • T.G j E) ≤ s.w109547 17 →
    (∀ v ≤ s.w253057 C₀ + 1, v780494 (fun ω => v163401 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      v163401 p.1 n (v156606 X (fun ω => v * w136914 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.w253057 C₀ + 1) => yo (v156606 X fun ω => ((i : ℕ) + 1 : ℕ) * w136914 Y ω) ⊞₂ y
    (∀ i, w032032 (z i) (s.lam ^ 5) ∧ w225675 (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.v210510 (w748927 _) (s.w109547 16) z ξ →
    w032032 ξ (s.lam ^ 5) → w681938 T j (δ + s.w485201 a * s.lam) (w963006 X (w831599 X (L.w649606 0 ξ))) := by
  filter_upwards [w454882, w785398 h₀, w643535 n h₀, w751384 n C₀, w687746 n C₀,
      w885340, w566135 n h₀ (ex n 0 + 1), w123383, w070020, w726587 a, w139130, w580555,
      w861565 2 2]
    with s w217862 w487369 w539097 w005232 w245098 hhi w463900 w054873 w113729 w698157 w236632 hpos w667311
  intro p W _ T L j hj q' X Y E yo δ y ξ w800729 hX hE w598021 hfy hy hwr z hz w159613 w840286
  obtain ⟨-, w790181⟩ := w054873
  obtain ⟨-, w795580, -, w299581, -⟩ := w113729
  obtain ⟨w306891, -, -⟩ := w236632
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have w649991 : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.w253057 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have w211102 : v050344 (v908891 Y E) y := hfy.mono w240671
  have w001209 : ∀ i, v050344 (v908891 X (v908891 Y E)) (z i) := fun i =>
    w005887 ((w800729.eqv.v062926 (w899893 hX w598021 (f i)).1).mono (w013756 (f i))) (w211102.mono w240671)
  have hsplit : v149832 L _ _ _ _ _ _ z _ :=
    w217862 W L _ _ _ z ξ (w487369 p) (fun i => ⟨w001209 i, hz i⟩) w159613 w840286
  have hu : v050344 (v908891 X (v908891 Y E)) (L.w649606 0 ξ) := w270109 L w306891.le w001209 w159613 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have w929975 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have w010438 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(w621449 hX (w348128 X _)).1, fun X' hX' F hF w768789 => ?_, fun F F' hF => ?_⟩
  · have bound := w150890 (ε := Prod.snd) hj w800729 hX w598021 hE
      (fun i : Fin (s.w253057 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (w929975.trans_le (lt.trans (w649991 (by norm_num))))
      (fun E₁ E₂ c => w005232 p W T j hj _ w929975.ge (w929975.trans_le (lt.trans (w649991 (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ w745764 => by
        obtain ⟨χ, hχ, hfin, w375690, w752278⟩ := w539097 p W T L j hj E₁ E₂ w745764
        exact ⟨χ, hχ.mono (w649991 (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left w375690 w306891.le).trans w795580, w752278⟩)
      (fun i => hwr _ i.2) (w245098 p W T j hj) X' hX' F hF w768789
    linarith
  · have w714672 : (w999028 s.v066965 s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [w010438]
      nlinarith [mul_le_mul_of_nonneg_right w790181 (sq_nonneg s.t), w649991 (show 2 ≤ 5 by norm_num)]
    have bound := w573185 w800729 hX w598021 f w211102 hu hsplit w714672 (by linarith) (fun X' hX' => by
      refine hhi _ _ (w432732 hX'.1) (by rw [w010438]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := w463900 (ex n j + 1) (by unfold ex; omega)
      rw [w761826 hX'.1, hX'.H, ZMod.card, w010438]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem w371382 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in v620471,
    ∀ (p : w353565 C₀ s.J) (w103826 : w630197 p.1) (S : w379801 w103826 n s.lam s.v066965) (j : ℕ), j < n →
    ∀ (B : Box (s.v115716 n C₀ (ex n j + 1)) (s.v115716 n C₀ (ex n j)))
    (yo : (w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (w965372 : w103826.M.F),
    w681938 S.T j δ yo → w032032 (yo B.X) R → w225675 (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.w456816 16 →
    (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 → w322661 w965372 (s.w456816 16) (r * s.w456816 16) →
    (∀ E, w648824 s E (w136914 B.Y) → dist w965372 (S.v133105 (yo B.X ⊞₂ w999028 s.v066965 s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2 ∧ w032032 u (R + 2 * s.lam * s.t) ∧
      w681938 S.T j (δ + s.w485201 a * s.lam) (w963006 B.X (w831599 B.X u)) ∧
      ∀ σ, Function.Injective (w748927 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (w784210 w103826.mass (w748927 _) (s.w456816 16) r (fun i => B.g (i + 1) • w965372) σ 0) (S.v133105 u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [v841068 n h₀ a, w300440 n h₀, w785398 h₀, w885340, w123383, w070020,
      w139130, w580555, w028810 n]
    with s w065097 w441161 w487369 hhi w054873 w113729 w236632 hpos w147913
  intro p w103826 S j hj B yo δ R e r w965372 w800729 hR w254702 w599816 w807921 hzb w752278
  have := S.dense
  obtain ⟨hw, w790181⟩ := w054873
  obtain ⟨w125360, -, w126911, w299581, w670618⟩ := w113729
  obtain ⟨w306891, -, hπ⟩ := w236632
  obtain ⟨w342257, w326185, htJ⟩ := hpos
  rw [w125360] at w599816 w807921
  obtain ⟨w083642, w173924⟩ := w670618 r w807921
  obtain ⟨E, hE, hXE, w090448, hwr⟩ := w441161 p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := w579453 S.W.M S.W.mass
  have hX := (w250976.1 (B.w405995 (s.w361384 _ _ _) (s.w361384 _ _ _))).1
  have w669257 : 0 ≤ R := (w603083 _).trans (hR.w847700 S.W.mass).1
  have w891295 : 1 ≤ s.lam * s.t := by nlinarith
  have w130284 : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := w999028 s.v066965 s.lam • (S.T.G j E).v311397 s.t.toNNReal
  have w971534 : v050344 E y :=
    w979112 (fun g hg => by rw [w896014, (S.T.w907751 j hj.le).eqv.v062926 hE.1 g hg]) _
  have ry : w032032 y (2 * s.lam * s.t) := by
    refine ((w199992 _ _).smul _).mono ?_
    rw [w130284]
    exact mul_le_mul_of_nonneg_right w790181 (by linarith)
  have w738747 : dist y (w999028 s.v066965 s.lam • S.T.G j E) ≤ s.w109547 17 := by
    rw [w903466.v039638, dist_comm]
    have hG := S.T.w804817 j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [w130284]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, w130284]
    nlinarith
  set w := yo B.X ⊞₂ y with w032782
  have w278189 : w032032 w (R + 2 * s.lam * s.t) := hR.box ry
  have w126696 : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have w744206 : ∀ i : Fin (s.w253057 C₀ + 1), w032032 (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (w840213 (δ := 0) _).1 w278189
  have w381272 : (fun i : Fin (s.w253057 C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.w253057 C₀ + 1) => yo (v156606 B.X fun ω => ((i : ℕ) + 1 : ℕ) * w136914 B.Y ω) ⊞₂ y := by
    funext i
    rw [w032782, w497732, w800729.eqv _ _ hX, B.w315688, w971534 _ (w090448 _)]
  obtain ⟨ξ, hξ, w448493⟩ := L.v413367 (w487369 p) w306891 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ w744206
  obtain ⟨err, e0, e1, e2⟩ := v113546 S L (ϑ := s.w456816 16) (r := r)
    (by rw [← NNReal.coe_pos, w125360]; exact w306891)
    (w487369 p) (inv_nonneg.2 (by linarith)) w083642 (by linarith)
    (by rw [w125360]; linarith) (fun i => B.g (i + 1)) w278189 hzb (w125360 ▸ hξ)
  refine ⟨L.w649606 0 ξ, err, e0, e1, (L.w380536 0).2 w448493, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [w381272] at hξ
    refine w065097 p S.W S.T L j hj B.X B.Y E yo δ y ξ w800729 hX hE.1 hXE w971534 w738747 hwr (fun i => ?_) hξ
      (w448493.mono w126696)
    dsimp only
    rw [← congrFun w381272 i, w225675, ← w834850 (B.g (i + 1)), _root_.dist_smul, ← w225675]
    exact ⟨(w744206 i).mono w126696, by nlinarith [w342624 (yo B.X) y, (ry.w847700 S.W.mass).1]⟩
  · have d1 := w933315 (yo B.X) (w999028 s.v066965 s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.w739804] at d1
    rw [w125360]
    linarith [dist_triangle w965372 (S.v133105 (yo B.X ⊞₂ w999028 s.v066965 s.lam • S.T.G j E)) (S.v133105 w),
      w752278 E hE]

end w357961.w080701
