import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w576143

theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (w951798 (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem w462990 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : w678714 g z) : w678714 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => w968506 h (hw l), hgen⟩

theorem w394168 {d s : ℕ} (X : w931289 d) (hy : X.w889322 s X.y) : w678714 s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem w722072 {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    w927390 D u = v511422 D u / ∏ i, u i := by
  unfold w927390 v511422
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem w992153 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (w927390 D u) = O.valuation (v511422 D u) := by
  rw [w722072, map_div₀, map_prod]
  simp [hu]

theorem w604350 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : v511422 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : v511422 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem w904435 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem w766518 {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    v992012 g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (w951798 σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((w951798 σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((w951798 σ Empty 1 1 0 0).2.2.1 i) m)

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (w951798 σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end w576143

open w576143 in
theorem w576143 : w863332 := by
  intro w184031 hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have w926297 := hG.1
  have w974735 : ∀ k, s ≤ G^[k] s := fun k => w926297.w016201 k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (w974735 k)
  have w751416 : v511422 (⇑X.D) u ≠ 0 := fun h => hω (by rw [w722072, h, zero_div])
  obtain ⟨hind, D, w296089, hchain⟩ := (w184031 X.K X.n (⇑X.D) u).2 w751416
  have w500772 := (w184031 X.K X.n D u).1 w296089
  obtain ⟨w442929, w592256⟩ := hRb s X.K X.n X.τ u (w394168 X hy) hind hu.2
  let E₀ : w198150 := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have w571516 := hS.1
  have w533920 := hS.2.1
  have w739702 := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → w854558 (G^[k] s) X.τ x →
      w854558 (G^[k'] s) X.τ x :=
    fun hk hx => w968506 (w926297.w324033 hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → w854558 (G^[k] s) u x → w854558 (G^[k'] s) u x :=
    fun hk hx => w968506 (w926297.w324033 hk le_rfl) hx
  have w778573 : ∀ {k : ℕ} {x : X.K}, w854558 (G^[k] s) X.τ x → w854558 (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (w592256 _ (w974735 k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, w854558 (G^[k] s) u x → w854558 (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (w592256 _ (w974735 k) x).2 hx
  have h0 : ∀ {x : X.K}, w854558 s X.τ x → w854558 (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → w854558 (G^[1] s) X.τ (k : X.K) :=
    (w571516 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have w313712 : w854558 (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have w575570 : ∀ a i, w854558 (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have w887369 : E₀.w889322 (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change w854558 (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact w313712
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact w739702 E₀ (G^[1] s) (X.D a) (u i) w887369 (hτ (k := 0) (by norm_num) (hu.2 i))
  have w457044 : ∀ i, w854558 (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (w571516 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, w854558 (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (w571516 E₀ _ _ _ (w575570 a i) (hτ (by norm_num) (w457044 i))).2.1
  have w549062 : w854558 (G^[4] s) X.τ (w927390 (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (w533920 E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have w684682 : ∀ a c, w854558 (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (w571516 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show w854558 (G^[1] s) X.τ (-X.y c) from
        (w571516 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have w183215 : ∀ a c, w854558 (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (w571516 E₀ _ _ _ (w684682 a c) (w684682 a c)).2.2.2.1
  set ω := w927390 (⇑X.D) u with w931269
  have w327009 : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases w869464 : ∃ x ∈ O, w854558 (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, w538510, hxs, j, hxj⟩ := w869464
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have w254762 : w854558 (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, w669210, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        w854558 (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) w254762⟩
      · have w702711 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 w538510) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ w702711, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (w571516 E₀ _ 1 x (hτ (k := 1) (by norm_num) w313712) w254762).1
    have w454381 : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have w666750 : v511422 (⇑X.D) (Function.update u j w) = D j x * v511422 (⇑X.D) u := by
      rw [hchain (Function.update u j w), w500772 j w, w669210]
    have w252782 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (w927390 (⇑X.D) (Function.update u j w)) := by
      rw [w931269, w992153 O _ hunit, w992153 O _ w454381, w666750, map_mul]
      have hpos : 0 < O.valuation (v511422 (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 w751416
      simpa using mul_lt_mul_of_pos_right w252782 hpos
    refine ⟨Function.update u j w, ⟨hn.trans w327009, fun l => ?_⟩, w454381, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using w968506 (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using w968506 w327009 (hu.2 l)
  ·
    push Not at w869464
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [w931289.Le] using hle)
    have w055743 : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have w108647 : w854558 (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have w632391 : 1 ≤ G^[4] s := by have := w926297.w877084 4 s; omega
    have hc : w854558 (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (w533920 E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [w549062, w108647])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, w766518 0 (hm.trans (w974735 4)),
          w766518 1 w632391, by simpa using w055743, ?_⟩
      simp
      field_simp
    have hl : w854558 (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (w533920 E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact w549062)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, w002415 _, w766518 0 (hm.trans (w974735 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : w854558 (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (w778573 hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ w055743 _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra w112245
      push Not at w112245
      have h' := mul_le_mul_left w112245 (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero w055743)
    have hOu : w032380 O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', w157548, w971176, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (w462990 (show G s ≤ G^[7] s from w926297.w324033 (i := 1) (by norm_num) le_rfl) w442929)
      w296089 hOu hc0 hcU hvc w869464
    have w919072 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → w854558 (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx w538510 => (hdom _ (hU hk hx)).1 w538510
    have w884893 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → w854558 (G^[k] s) u x →
        w854558 (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine w904435 O' hx0 (w919072 hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (w919072 hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      w884893 (k := 2) (by norm_num) (hU (by norm_num) (w778573 (h0 (hu.2 i)))) (w778573 (w457044 i))
        (hunit i)
    have w704168 : X.w767388 O' := by
      refine ⟨⟨fun q => by simpa using w157548.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact w919072 (k := 1) (by norm_num) (w778573 (h0 (hy.2 a))) (hO.1.2 a)
      · exact w884893 (k := 4) (by norm_num) (hU (by norm_num) (w778573 (w684682 a c)))
          (w778573 (w183215 a c)) (hO.2 a c hac)
    have w800835 : w032380 O' u := ⟨w704168.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind w296089 w800835 w971176
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨w800835.1, fun i => w800835.2 (I i)⟩,
      fun i => w968506 w327009 (hu.2 (I i)), hI⟩,
      w968506 (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', w471095, w630672⟩ := hf O' w157548
      have hu'' := w471095 w704168
      have w227209 : O'.valuation (v511422 D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (w604350 O' D w971176 fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (w927390 (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [w992153 O' _ hu'', hchain u'', map_mul, w931269, w992153 O' _ hu']
        exact mul_le_of_le_one_left' w227209
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [w931289.Le] using w630672) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end w439130.w705092.w374723
