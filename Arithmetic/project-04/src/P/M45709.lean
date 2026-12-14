module
public import P.M27192
import P.M14570
import P.M00348
import P.M40697
import P.M40697
public import P.M50171
public import P.M09196
public import P.M52607

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466 w565168
private theorem w941522 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.w439130.w181769.w643535 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam (w439130.w181769.v066965 s)) (L : w326873 W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
    ∃ χ : w560912 L.S, w032032 χ (s.lam ^ 2) ∧ L.w991640 χ ≠ ∞ ∧ (L.w991640 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.w649606 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (v642264 E₁ E₂ i) ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [w439130.w181769.w751384 n C₀,
    w439130.w181769.w123383,
    w439130.w181769.w070020,
    w439130.w181769.w580555,
    w439130.w181769.w861565 2 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 3 (w439130.w181769.w056155 (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, w513829⟩ hl₂ w016268 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast w016268.trans k₁
  have w374330 : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (w922450 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (w439130.w181769.v594492 s)⌉₊ : ℝ) ≤ 2 * (s.lam * (w439130.w181769.v594492 s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (w439130.w181769.v594492 s) by positivity), show 1 ≤ s.lam * (w439130.w181769.v594492 s) by nlinarith]
  have R₃ : (⌈s.lam * (w439130.w181769.v594492 s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(v489123 (w439130.w181769.v066965 s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, w305471⟩ := w365650 L p.1 (by omega) (w941522 _ p.1 w374330) (w389865 T j E₁ E₂) ⌈s.lam * (w439130.w181769.v594492 s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.w924127 j hj _ _ c E₁ E₂ k₃ (w941522 _ p.1 w374330) hE).trans <|
      calc 7 * s.lam * √(v489123 (w439130.w181769.v066965 s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (w305471 i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (w439130.w181769.v594492 s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (w439130.w181769.v594492 s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.w439130.w181769.v841068 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w191378 : 2 * a + 3 ≤ w439130.w181769.v080436.al) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1)
    [W.IsDense] (T : v298554 W n s.lam (w439130.w181769.v066965 s)) (L : w326873 W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) (Y : w131897 → ZMod q') (E : w131897 → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : w560912 L.S), w681938 T j δ yo → w369767 X → w369767 E → Indep X (v908891 Y E) → v050344 E y →
    dist y (w999028 (w439130.w181769.v066965 s) s.lam • T.G j E) ≤ s.w109547 17 →
    (∀ v ≤ s.w253057 C₀ + 1, v780494 (fun ω => v163401 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      v163401 p.1 n (v156606 X (fun ω => v * w136914 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.w253057 C₀ + 1) => yo (v156606 X fun ω => ((i : ℕ) + 1 : ℕ) * w136914 Y ω) ⊞₂ y
    (∀ i, w032032 (z i) (s.lam ^ 5) ∧ w225675 (z i) ≤ 2 * (w439130.w181769.v594492 s) ^ 2 * s.lam) → L.v210510 (w748927 _) (s.w109547 16) z ξ →
    w032032 ξ (s.lam ^ 5) → w681938 T j (δ + (w439130.w181769.w485201 s) a * s.lam) (w963006 X (w831599 X (L.w649606 0 ξ))) := by
  filter_upwards [w439130.w181769.w454882,
    w439130.w181769.w785398 h₀,
    w439130.w181769.w643535 n h₀,
    w439130.w181769.w751384 n C₀,
    w439130.w181769.w687746 n C₀,
    w439130.w181769.w885340,
    w439130.w181769.w566135 n h₀ (ex n 0 + 1) (by unfold ex; omega),
    w439130.w181769.w123383,
    w439130.w181769.w070020,
    w439130.w181769.w726587 a (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w139130,
    w439130.w181769.w580555,
    w439130.w181769.w861565 2 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))] with s splits w946033 w482450
    w548004 mod w221179 log ⟨_, hi⟩ ⟨_, w375690, _, hτ, _⟩ w476332 ⟨w370961, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX w971534 hy wrap z hz hξ range
  clear w191378
  let f : Fin (s.w253057 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have w197121 : v050344 (v908891 Y E) y := w971534.mono w240671
  have w001209 : ∀ i, v050344 (v908891 X (v908891 Y E)) (z i) := fun i =>
    w005887 ((h.eqv.v062926 (w899893 hX iX (f i)).1).mono (w013756 (f i))) (w197121.mono w240671)
  have hs : v149832 L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (w946033 p) (fun i => ⟨w001209 i, hz i⟩) hξ range
  have hu := w270109 L w370961.le w001209 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (w439130.w181769.v594492 s) ≤ s.lam ^ 2 := by nlinarith
  have w592013 : ((s.lam * (w439130.w181769.v594492 s)).toNNReal : ℝ) = s.lam * (w439130.w181769.v594492 s) := Real.coe_toNNReal _ (by nlinarith)
  have w324670 : (((w439130.w181769.v594492 s) ^ 2).toNNReal : ℝ) = (w439130.w181769.v594492 s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(w621449 hX (w348128 X _)).1, fun X' hX' F hF w768789 => ?_, fun F F' hF => ?_⟩
  · refine (w150890 (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.w253057 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (w439130.w181769.v594492 s)).toNNReal)
      (w592013.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => w548004 p W T j hj _ w592013.ge (w592013.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF w768789).trans (by linarith)
    obtain ⟨χ, w650656, fin, dg, w305471⟩ := w482450 p W T L j hj E₁ E₂ hE
    exact ⟨χ, w650656.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg w370961.le).trans w375690, w305471⟩
  · refine (w573185 h hX iX f w197121 hu hs (a := ((w439130.w181769.v594492 s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [w324670]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (w439130.w181769.v594492 s)), pow (show 2 ≤ 5 by norm_num)]
    · refine w221179 _ _ (w432732 hX'.1) (by rw [w324670]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [w761826 hX'.1, hX'.H, ZMod.card, w324670]
      nlinarith
theorem _root_.w439130.w181769.w371382 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w191378 : 2 * a + 3 ≤ w439130.w181769.v080436.al) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (w103826 : w630197 p.1)
    (S : w379801 w103826 n s.lam (w439130.w181769.v066965 s)) (j : ℕ), j < n → ∀ (B : Box (s.v115716 n C₀ (ex n j + 1)) (s.v115716 n C₀ (ex n j)))
    (yo : (w131897 → ZMod (s.v115716 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (w965372 : w103826.M.F),
    w681938 S.T j δ yo → w032032 (yo B.X) R → w225675 (yo B.X) ≤ (w439130.w181769.v594492 s) ^ 2 * s.lam → R + 3 * s.lam * (w439130.w181769.v594492 s) ≤ r * s.w456816 16 →
    (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 → w322661 w965372 (s.w456816 16) (r * s.w456816 16) →
    (∀ E, w648824 s E (w136914 B.Y) → dist w965372 (S.v133105 (yo B.X ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2 ∧ w032032 u (R + 2 * s.lam * (w439130.w181769.v594492 s)) ∧
      w681938 S.T j (δ + (w439130.w181769.w485201 s) a * s.lam) (w963006 B.X (w831599 B.X u)) ∧
      ∀ σ, Function.Injective (w748927 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (w784210 w103826.mass (w748927 _) (s.w456816 16) r (fun i => B.g (i + 1) • w965372) σ 0) (S.v133105 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [w439130.w181769.v841068 n h₀ a (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w094080 n h₀,
    w439130.w181769.w785398 h₀,
    w439130.w181769.w885340,
    w439130.w181769.w123383,
    w439130.w181769.w070020,
    w439130.w181769.w139130,
    w439130.w181769.w580555,
    w439130.w181769.w028810 n (w439130.w181769.w293353 (n : ℝ))]
    with s shadow hat w946033 clip ⟨hw, hi⟩ ⟨w456816, _, w152148, hτ, w484530⟩ ⟨w370961, _, hπ⟩ ⟨ht, hl, w513829⟩ hn p w103826 S j hj B yo δ R e r
    w965372 h hR hm hr hr' hz he
  clear w191378
  obtain ⟨E, hE, w680519, w269027, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := w579453 S.W.M S.W.mass
  have hX := (w250976.1 (B.w405995 (s.w361384 _ _ _) (s.w361384 _ _ _))).1
  have hR₀ : 0 ≤ R := (w603083 _).trans (hR.w847700 S.W.mass).1
  have lt : 1 ≤ s.lam * (w439130.w181769.v594492 s) := by nlinarith
  rw [w456816] at hr hr'
  have coe : ((w439130.w181769.v594492 s).toNNReal : ℝ) = (w439130.w181769.v594492 s) := Real.coe_toNNReal _ (by linarith)
  set y := w999028 (w439130.w181769.v066965 s) s.lam • (S.T.G j E).v311397 (w439130.w181769.v594492 s).toNNReal
  have w971534 : v050344 E y := w979112 (fun g hg => by rw [w896014, (S.T.w907751 j hj.le).eqv.v062926 hE.1 g hg]) _
  have ry : w032032 y (2 * s.lam * (w439130.w181769.v594492 s)) := ((w199992 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (w999028 (w439130.w181769.v066965 s) s.lam • S.T.G j E) ≤ s.w109547 17 := by
    rw [w903466.v039638, dist_comm]
    refine clip _ _ (S.T.w804817 j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.w804817 j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have w278189 : w032032 (yo B.X ⊞₂ y) (R + 2 * s.lam * (w439130.w181769.v594492 s)) := hR.box ry
  have small : R + 2 * s.lam * (w439130.w181769.v594492 s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have w744206 : ∀ i : Fin (s.w253057 C₀ + 1), w032032 (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (w439130.w181769.v594492 s)) := fun i =>
    (w840213 (δ := 0) _).1 w278189
  have w351979 : (fun i : Fin (s.w253057 C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.w253057 C₀ + 1) => yo (v156606 B.X fun ω => ((i : ℕ) + 1 : ℕ) * w136914 B.Y ω) ⊞₂ y :=
    funext fun i => by rw [w497732, h.eqv _ _ hX, B.w315688, w971534 _ (w269027 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.v413367 (w946033 p) w370961 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ w744206
  obtain ⟨err, e₀, e₁, e₂⟩ := v113546 S L (ϑ := s.w456816 16) (r := r) (by rw [← NNReal.coe_pos, w456816]; exact w370961) (w946033 p) hJ₀
    (w484530 r hr').1 (by positivity) (by rw [w456816]; linarith) (fun i => B.g (i + 1)) w278189 hz (w456816 ▸ hξ)
  refine ⟨L.w649606 0 ξ, err, e₀, e₁, (L.w380536 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 w680519 w971534 hy wrap (fun i => ?_) (w351979 ▸ hξ)
      (range.mono small)
    rw [← w351979]
    refine ⟨(w744206 i).mono small, ?_⟩
    rw [w225675, ← w834850 (B.g (i + 1)), _root_.dist_smul, ← w225675]
    nlinarith [w342624 (yo B.X) y, (ry.w847700 S.W.mass).1]
  · have w454467 := w933315 (yo B.X) (w999028 (w439130.w181769.v066965 s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.w739804] at w454467
    rw [w456816]
    linarith [dist_triangle w965372 (S.v133105 (yo B.X ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • S.T.G j E)) (S.v133105 (yo B.X ⊞₂ y)), he E hE,
      (w484530 r hr').2]
end w357961.w080701
