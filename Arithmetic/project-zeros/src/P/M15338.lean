module

public import P.M06294
public import P.M53358
public import P.M40615
public import P.M34345
public import P.M56539
public import P.M81807
public import P.M79461

@[expose] public section

noncomputable section

namespace w920300.w403676.w062624.w684965

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676.v774328 w920300.w403676.v774328.w175802

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w755722 (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem w795829 (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem w623538 (q : ℕ) (a : ℝ) :
    (w459726 (0 : M.F) q).step a = w264436 fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [w459726, w768039, w023178.w120855, w560912.w328518, w560912.w767154, sub_nonpos]

theorem w639782 (q : ℕ) (a : ℝ) :
    (w459726 (0 : M.F) q).step a = (w459726 (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [w623538, w623538]
  simp only [w755722 a]

theorem w329736 (κ : ℝ) (b w669257 : ℕ) (θ x : ℝ) :
    w803127 κ b w669257 θ x = (((b : ℤ) * ⌊min (max (x / κ + w669257 + θ) 0) (2 * (w669257 : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold w803127
  push_cast
  ring

theorem w722141 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b w669257 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (w242690 c g hg hκ b w669257 θ q).step a = ⨆ t ∈ {t | a ≤ w803127 κ b w669257 θ t}, (c.step t).w324956 g q := by
  simp only [w242690, w560912.w900059, w569116.w324956, w023178.w120855]

theorem w018680 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b w669257 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (w242690 c g hg hκ b w669257 θ q).step a = (w242690 c g hg hκ b w669257 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [w722141, w722141]
  simp only [Set.mem_setOf_eq, w329736, w795829 a]

theorem w637916 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b w669257 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (w043825 c g hg hκ b w669257 θ q).step a = (w043825 c g hg hκ b w669257 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  w601811.w301377 (w639782 q) (w018680 c hg hκ b w669257 θ q) a

theorem w729896 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * w669257 ≤ n) (hnq : n ≤ q) :
    w223023 q w669257 (n - 2 * w669257) (w408787 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ)))) ≤
      (w043825 c g hg hκ b w669257 θ q).step (n : ℝ) := by
  have w336326 : κ ≠ 0 := hκ.ne'
  have w743982 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ w803127 κ b w669257 θ t → (c.step t).w324956 g q ≤ (w242690 c g hg hκ b w669257 θ q).step x := by
    intro t x hx
    rw [w722141]
    exact le_iSup₂_of_le t hx le_rfl
  have w556693 : ∀ x : ℝ, x < 0 → (w242690 c g hg hκ b w669257 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have w438269 := (c.w324956 g hg q).top
    simp only [w569116.w324956, w023178.w120855] at w438269
    rw [← w438269]
    exact iSup_le fun t => hxi t x (hx.le.trans (w443719 κ b w669257 θ t))
  have w378092 : ∀ i ∈ w897269 w669257 b, i ≤ 2 * w669257 ∧ w803127 κ b w669257 θ (κ * ((i : ℝ) - w669257 - θ)) = i := by
    intro i hi
    simp only [w897269, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, w053627⟩, rfl⟩ := hi
    have w777486 : k * b ≤ 2 * w669257 :=
      calc k * b ≤ (2 * w669257 / b) * b := Nat.mul_le_mul_right _ w053627
        _ ≤ 2 * w669257 := Nat.div_mul_le_self _ _
    refine ⟨w777486, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (w669257 : ℝ) := by exact_mod_cast w777486
    unfold w803127
    rw [mul_div_cancel_left₀ _ w336326]
    have h0 : ((k * b : ℕ) : ℝ) - w669257 - θ + w669257 + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff w743982.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (w459726 (0 : M.F) q).step (n : ℝ) ≤ (w043825 c g hg hκ b w669257 θ q).step (n : ℝ) := by
    show _ ≤ (w459726 (0 : M.F) q ⊞₂ w242690 c g hg hκ b w669257 θ q).step (n : ℝ)
    rw [w560912.w823686]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [w556693 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ w897269 w669257 b, ((c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g i).map
      (w165934 ((X : K[X]) ^ (n - i)) i q) ≤ (w043825 c g hg hκ b w669257 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨w264240, hri⟩ := w378092 i hi
    have w660186 : i ≤ n := w264240.trans hn
    have w513829 := w194744.w516251 (c.step (κ * ((i : ℝ) - w669257 - θ))) hg w660186 hnq
    have hC := w164368.w926835 ((c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g i) (n - i) q
    have w899486 : (w459726 (0 : M.F) q).step (n : ℝ) ≤ (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (w459726 (0 : M.F) q).anti (by push_cast [w660186]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q ⊓ (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (w043825 c g hg hκ b w669257 θ q).step (n : ℝ) := by
      show _ ≤ (w459726 (0 : M.F) q ⊞₂ w242690 c g hg hκ b w669257 θ q).step (n : ℝ)
      rw [w560912.w823686]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [w660186]
      linarith
    calc _ ≤ ((w459726 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q) ⊓
          (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (w513829.trans (le_of_eq (sup_comm _ _))) hC
      _ = (w459726 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q ⊓
          (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ w899486
      _ ≤ _ := sup_le hU hJC
  unfold w223023
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [v747052.Sub.v750146]
  unfold w408787
  refine iSup₂_le fun i hi => ?_
  have w264240 := (w378092 i hi).1
  rw [← v747052.Sub.v750146, v747052.Sub.v708928,
    w042289.w250377 _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * w669257 + (2 * w669257 - i) = n - i by omega]
  exact hV i hi


theorem w820447 {L : Type*} [w694147 L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ w919496.v560712 Z Y := by
  have m := w919496.w391512 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := w919496.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := w919496.strict.monotone inf_le_left
  unfold w919496.v560712
  linarith

theorem w338727 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end w920300.w403676.w062624.w684965

namespace w920300.w403676.w062624

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 MeasureTheory w920300.w403676.v774328 w920300.w403676.v774328.w175802

variable {K : Type} [Field K] {M : w322504.{0} K}

open w684965 in
theorem w323269 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    {z : M.F} (hz : w327685 z w669257) {q : ℕ} (hq : 2 * w669257 ≤ q) :
    ((q : ℝ) - (2 * w669257 : ℕ)) * w473527 g w669257 b (w338620 c κ w669257 θ) z ≤
      √(q : ℝ) * dist (w459726 (z.v933416 w669257) q) (w043825 c g hg hκ b w669257 θ q) := by
  show ((q : ℝ) - (2 * w669257 : ℕ)) * w473527 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) z ≤ _
  classical
  have w378092 : ∀ n : ℕ, 2 * w669257 ≤ n → n ≤ q →
      w473527 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) z ≤
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((w043825 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := w820447 (Z := (w459726 (z.v933416 w669257) q).step (n : ℝ))
      (w729896 c hg hκ hb θ hn hnq)
    rw [w322504.w230914, w322504.w230914] at h
    have hc := w399676 (M := M) (k := n - 2 * w669257) (q := q) (by omega)
      (w408787 g w669257 b fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) (w022620 z w669257)
    rw [← w005511 hz hn hnq] at hc
    unfold w473527
    linarith
  have hint := w560912.w575189 (w459726 (z.v933416 w669257) q) (w043825 c g hg hκ b w669257 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((w043825 c g hg hκ b w669257 θ q).step a) =
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((w043825 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [w590277 hz q a, w637916 c hg hκ b w669257 θ q a, hc, Int.cast_natCast]
  have w347990 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((w043825 c g hg hκ b w669257 θ q).step a) =
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((w043825 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((w043825 c g hg hκ b w669257 θ q).step a) :=
    fun a => sub_nonneg.2 (w919496.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * w669257) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (w338727 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * w669257) q,
      w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((w043825 c g hg hκ b w669257 θ q).step (n : ℝ)) ≤
        ∫ a, w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((w043825 c g hg hκ b w669257 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => w347990 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * w669257) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * w669257 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have w800715 : ((q : ℝ) - (2 * w669257 : ℕ)) * w473527 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * w669257) q,
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((w043825 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact w378092 n (by omega) hn.2
  have w749115 : w357961.v296260 (M.Sub (Fin q)) = q := by
    rw [w322504.w414012, hM]
    simp
  calc _ ≤ _ := w800715
    _ ≤ _ := hsum
    _ ≤ √(w357961.v296260 (M.Sub (Fin q))) * dist (w459726 (z.v933416 w669257) q) (w043825 c g hg hκ b w669257 θ q) := hint.2
    _ = _ := by rw [w749115]

end w920300.w403676.w062624
