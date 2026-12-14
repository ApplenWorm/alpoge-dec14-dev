module
public import P.M00728
public import P.M57344
public import P.M35996
public import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750 w439130.V.w214750.v131027
open w439130.v262029.w374723
open w439130.V.w564828.v131027 (v485645 w110534)
open w439130.V.w564828.w772755 (v333374)
open w439130.V.w564828.w772755.w071360 (w146596 v757872 w139033 w955606 w673005 w714034)

variable {G : ℕ → ℕ}

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem w324144 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem w666759 {X : w289150} {g n : ℕ} (hgn : g ≤ n) (hX : X.v074912 g) : X.v074912 n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => w968506 hgn (hX.size.1 j), fun l => w968506 hgn (hX.size.2.1 l),
      fun i => w968506 hgn (hX.size.2.2 i)⟩⟩

private theorem w522612 {X : w289150} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (w573381 : X.w026923 g v) : X.w026923 n v :=
  ⟨w573381.1, w573381.2.1, fun a i => w968506 hgn (w573381.2.2 a i)⟩

private theorem w594278 {X : w289150} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.w131981 g e J) : X.w131981 n e' J := by
  obtain ⟨hS, hT, w285604, w319278⟩ := hX
  have w513829 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w285604.1
  have w393615 : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have w681963 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨w666759 hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right w393615 w513829),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right w393615 w513829)⟩,
    ⟨w681963.trans w285604.1, fun k => le_trans (mul_le_mul_of_nonneg_right w681963 (w324144 _)) (w285604.2 k)⟩,
    fun f hf => w319278 f (w968506 he hf)⟩

private def w328027 (X : w289150) {g : ℕ} (hX : X.v074912 g) : w198150 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem w643710 (hS : v074912.v602443 G) (hD : w857359 G) {X : w289150} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.v074912 g) (w573381 : X.w026923 g v) (hgn : g ≤ n) {h : X.K}
    (hh : w854558 n X.y h) (a : Fin r) : w854558 (G^[2] n) X.y (v a h / h) := by
  have w876650 := w666759 hgn hX
  have h1 : w854558 (G n) X.y (v a h) := (hD X n (Fin r) v w876650 (w522612 hgn w573381)).2.1 a h hh
  have h2 : w854558 (G n) X.y h⁻¹ := (hS.1 (w328027 X w876650) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (w328027 X w876650) (G n) _ _ h1 h2).2.1

private theorem w904605 (hG : w767388 G) (hS : v074912.v602443 G) (hD : w857359 G) {X : w289150} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.v074912 g) (w573381 : X.w026923 g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, w854558 n X.y (f k)) : w854558 (G^[3] n) X.y (w693344 v f) := by
  have w876650 := w666759 hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX w573381).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have w367731 : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.w016201 2 n))
  exact (hS.2.1 (w328027 X w876650) (G^[2] n) (Fin r)).2 _ w367731 fun a k => w643710 hS hD hX w573381 hgn (hf k) a

private theorem w014931 {X : w289150} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (w573381 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, v757872 v f b x = 0 := by
  intro x hx
  rw [w139033]
  simp [w573381 _ x hx]

private theorem w162371 (hG : w767388 G) (hS : v074912.v602443 G) (hD : w857359 G) {X : w289150} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.v074912 g) (w573381 : X.w026923 g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, w854558 n X.y (f k)) (w029106 : w693344 v f ≠ 0) (b : Fin r) {h : X.K} (w767044 : h ≠ 0)
    (hh : w854558 n X.y h) : w854558 (G^[5] n) X.y (v757872 v f b h) := by
  have w876650 := w666759 hgn hX
  have w759487 : v757872 v f b h * w693344 v f = h * w693344 v (Function.update f b h) := w955606 v f w029106 b w767044
  have heq : v757872 v f b h = h * w693344 v (Function.update f b h) * (w693344 v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ w029106]; exact w759487
  have h1 := w904605 hG hS hD hX w573381 hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := w904605 hG hS hD hX w573381 hgn hf
  have h3 : w854558 (G^[3] n) X.y h := w968506 (hG.w016201 3 n) hh
  have h4 : w854558 (G^[4] n) X.y (h * w693344 v (Function.update f b h)) :=
    (hS.1 (w328027 X w876650) _ _ _ h3 h1).2.1
  have h5 : w854558 (G^[4] n) X.y (w693344 v f)⁻¹ := (hS.1 (w328027 X w876650) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (w328027 X w876650) _ _ _ h4 h5).2.1

private theorem w397270 (hG : w767388 G) (hS : v074912.v602443 G) (hD : w857359 G) (hW : w405352 G)
    {X : w289150} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.v074912 g) (w573381 : X.w026923 g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, w854558 g X.y (f k)) (w029106 : w693344 v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : w854558 g X.y x) :
    w854558 (G^[6] g) X.y (v333374 (v757872 v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.w016201 5 g
  exact hW X (G^[5] g) j (v757872 v f ∘ a) x (w666759 h5 hX) (hj.trans h5)
    (fun l => ⟨w014931 w573381.1 f (a l),
      fun i => w162371 hG hS hD hX w573381 le_rfl hf w029106 (a l) (hT i) (hX.size.2.2 i)⟩)
    (w968506 h5 hx)

private theorem w307759 (w683356 : w110534) (w : Option Nat.Primes) (x y : ℚ) :
    w440787 w (x * y) = w440787 w x * w440787 w y := by
  rw [← w683356.1, map_mul, w683356.1, w683356.1]

private theorem w371258 (w683356 : w110534) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ w440787 w x := by
  rw [← w683356.1]; exact (v485645 w).nonneg x

private theorem w741706 (X : w289150) (w683356 : w110534) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (w036682 : ∀ h ∈ Φ', X.w806907 E w h → w440787 w (X.z.val (D h)) * V ≤ w440787 w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    w440787 w (X.z.val (D y)) * V ≤ max 1 (w440787 w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, w440787 w x = v485645 w x := fun x => (w683356.1 w x).symm
  simp only [hab] at w036682 ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (v485645 w t) := le_max_left _ _
  have w245137 : v485645 w t ≤ max 1 (v485645 w t) := le_max_right _ _
  have hM2 : max 1 (v485645 w t) ≤ max 1 (v485645 w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, w374404.v767216, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, w557345, h2Φ⟩ := hmem hy
  have w573277 : X.z.val (1 + y) = 1 + t := by
    rw [w374404.v854966 X.z X.z.A.one_mem hyA, w374404.v511997, htv]
  have w358487 : y = -1 → t = -1 := fun h => by
    rw [← htv, h, w374404.v286949 X.z X.z.A.one_mem, w374404.v511997]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := w683356.2.1 q
    have w909545 : ∀ h, v485645 (some q) (X.z.val h) = 1 → X.w806907 E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← w683356.1]; exact h1
    rcases lt_trichotomy (v485645 (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := w358487 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : v485645 (some q) (X.z.val (1 + y)) = 1 := by
        rw [w573277]; exact w714034 hna hlt
      have hk := w036682 (1 + y) (w557345 hne1) (w909545 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := w036682 y hyΦ (w909545 _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have w846707 : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨w050955, hiv⟩ := w374404.v122144 X.z X.isLocal hyA w846707
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [w358487 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : v485645 (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have w356534 : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [w374404.v854966 X.z X.z.A.one_mem w050955, w374404.v511997, hiv, htv]
      have hg : v485645 (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [w356534]; exact w714034 hna hinv
      have hk := w036682 (1 + y⁻¹) (h2Φ hne1) (w909545 _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have w118537 : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, w374404.v939105 X.z (X.z.A.neg_mem hy2) (hDA hy), w374404.v286949 X.z hy2,
          w374404.v855644 X.z hyA, htv]
      rw [w118537, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := w036682 y hyΦ (fun q hq w880555 => absurd ⟨q, hq, w880555⟩ hw)
    rw [htv] at hk
    calc _ ≤ v485645 w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (w245137.trans hM2) hV'

theorem w996424 : w881289 := by
  intro w683356 _ G G' hL hS _ hD w858821 hW X E Φ S r m g v J hR hΦ w573381 w430589 hm
  classical
  have hG := hL.1
  have hX := hR.1
  have w404670 : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, w854558 g X.y h := hΦ.1.2
  have w571671 : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), w854558 (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (w968506 (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX w573381).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => w693344 v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => v333374 (v757872 v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ w693344 v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have w262257 : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have w233430 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have w261227 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, v333374 (v757872 v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have w841792 : ∀ y ∈ Y, w854558 (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact w397270 hG hS hD hW hX w573381 w404670 (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (w430589.2 x hx)
  have w914150 : ∀ h ∈ Φ', w854558 (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact w968506 (hG.w016201 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have w215507 := w841792 y hy
      have w939296 := hS.1 (w328027 X hX) (G^[6] g) y y w215507 w215507
      have s1 : w854558 (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact w939296.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have w890278 : w854558 (G^[7] g) X.y y⁻¹ := w939296.2.2.2.1
      have w550863 : w854558 (G^[7] g) X.y y := w968506 (hG.w324033 (by norm_num) le_rfl) w215507
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact w968506 (hG.w324033 (by norm_num) le_rfl) w215507
      · exact (hS.1 (w328027 X hX) _ _ _ s1 w550863).1
      · exact w968506 (hG.w324033 (by norm_num) le_rfl) w890278
      · exact (hS.1 (w328027 X hX) _ _ _ s1 w890278).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => v333374 (v757872 v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have w499421 : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have w485231 : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ w499421
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have w140745 : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := w430589.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.w016201 1 g)
    have w560602 : (r + 1) ^ m * S.card ≤ G^[2] g := hG.v904578 a2 a3
    have w531508 : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.v904578 (hm.trans (hG.w016201 2 g)) w560602
    have w142267 : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.v904578 (hG.up a1 (by norm_num)) w531508
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.v904578 ((Nat.le_add_left 4 g).trans (hG.w877084 4 g)) (w485231.trans w142267)
    have w955566 : Φ.card + 4 * Y.card ≤ G^[6] g := hG.v707039 (w140745.trans (hG.w016201 5 g)) a7
    exact h1.trans (hG.up w955566 (by norm_num))
  have w378092 : ∀ n, G^[8] g ≤ n → X.w302273 n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => w968506 hn (w914150 h hh)⟩, w262257,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have w073579 : X.w131981 g (G g) J := w594278 le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have w999325 : X.w131981 (G^[8] g) (G (G^[8] g)) J := by
    refine w594278 (hG.w016201 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have w098420 := (w858821 X E Φ g (Fin r) v J w073579 hΦ w573381).1
  have w336792 := (w858821 X E Φ' (G^[8] g) (Fin r) v J w999325 (w378092 _ le_rfl) (w522612 (hG.w016201 8 g) w573381)).1
  refine ⟨Φ', w378092 _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨w661260, ⟨w085608, w029106, w090100, hV0⟩, -⟩ := w098420 w
  obtain ⟨-, -, hle'⟩ := w336792 w
  have w802511 : w085608 ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (w029106 k).1, w090100⟩
  have w252762 : ∀ k, w854558 (G^[8] g) X.y (w085608 k) :=
    fun k => w968506 (hG.w016201 8 g) (hΦs _ (w029106 k).1)
  have w584815 : (w146596 v w085608).det ≠ 0 := w090100
  refine ⟨w085608, (w146596 v w085608)⁻¹, w029106, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 w584815), ?_⟩
  intro x hx hx1 a
  change w440787 w (X.z.val (v333374 (v757872 v w085608 ∘ a) x)) * X.w497895 E Φ v w ^ 2 ^ m ≤
    X.w497895 E Φ' v w ^ 2 ^ m
  obtain ⟨V, w165578⟩ : ∃ V, X.w497895 E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', w284340⟩ : ∃ V', X.w497895 E Φ' v w = V' := ⟨_, rfl⟩
  rw [w165578] at w661260 hV0
  rw [w165578, w284340]
  simp only [w284340] at hle'
  have w528567 : V ≤ V' := by
    rw [hV0]; exact hle' w085608 fun k => ⟨hsub (w029106 k).1, (w029106 k).2⟩
  have w971667 : ∀ b, ∀ h ∈ Φ', v757872 v w085608 b h ∈ X.z.A := by
    intro b h hh
    have hs := w162371 hG hS hD hX w573381 (hG.w016201 8 g) w252762 w090100 b (w262257 h hh) (w914150 h hh)
    rw [w571671] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have w036682 : ∀ b : Fin r, ∀ h ∈ Φ', X.w806907 E w h →
      w440787 w (X.z.val (v757872 v w085608 b h)) * V ≤ w440787 w (X.z.val h) * V' := by
    intro b h hh w820797
    have w767044 := w262257 h hh
    have w500772 : ∀ k, w854558 (G^[8] g) X.y (Function.update w085608 b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using w914150 h hh
      · simpa [Function.update_apply, hk] using w252762 k
    have w066881 : w693344 v w085608 ∈ X.z.A :=
      hAn 3 _ (w904605 hG hS hD hX w573381 le_rfl fun k => hΦs _ (w029106 k).1) (by norm_num)
    have w894543 : h ∈ X.z.A := hAn 8 _ (w914150 h hh) (by norm_num)
    have w258653 : w693344 v (Function.update w085608 b h) ∈ X.z.A := by
      have hs := w904605 hG hS hD hX w573381 (hG.w016201 8 g) w500772
      rw [w571671] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have w759487 : v757872 v w085608 b h * w693344 v w085608 = h * w693344 v (Function.update w085608 b h) :=
      w955606 v w085608 w090100 b w767044
    have hv' := congrArg (fun z => w440787 w (X.z.val z)) w759487
    simp only [w374404.v939105 X.z (w971667 b h hh) w066881, w374404.v939105 X.z w894543 w258653, w307759 w683356] at hv'
    have w974735 : w440787 w (X.z.val (w693344 v (Function.update w085608 b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, w820797⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (w029106 k).1, (w029106 k).2⟩ : w085608 k ∈ Φ' ∧ X.w806907 E w (w085608 k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left w974735 (w371258 w683356 _ _)
  have w424931 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      w440787 w (X.z.val (v757872 v w085608 b (v333374 (v757872 v w085608 ∘ a) x))) ≤
        V' / V * max 1 (w440787 w (X.z.val (v333374 (v757872 v w085608 ∘ a) x))) ^ 2 := by
    intro j hj a b
    have w315501 := w261227 w085608 w802511 j hj a x hx
    have hyA : v333374 (v757872 v w085608 ∘ a) x ∈ X.z.A := hAn 6 _ (w841792 _ w315501) (by norm_num)
    have hDA : v333374 (v757872 v w085608 ∘ a) x ≠ 0 → v757872 v w085608 b (1 + (v333374 (v757872 v w085608 ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (v333374 (v757872 v w085608 ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact w971667 b _ ((w233430 _ w315501 hy0).2.2 h1)
    have h := w741706 X w683356 E w Φ' (v757872 v w085608 b) V V' (w661260.le.trans w528567) (w036682 b) _ (w233430 _ w315501) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ w661260]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ w661260, one_mul]; exact w528567
  have hch := w673005 (v757872 v w085608) (fun z => w440787 w (X.z.val z)) (fun z => w371258 w683356 _ _) he
    hx1 w424931 m le_rfl a
  have w671926 := w371258 w683356 w (X.z.val (v333374 (v757872 v w085608 ∘ a) x))
  have h1 : w440787 w (X.z.val (v333374 (v757872 v w085608 ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right w671926 he) hch
  calc w440787 w (X.z.val (v333374 (v757872 v w085608 ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos w661260 _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos w661260 _).ne']

end w439130.V.w214750.w772755
