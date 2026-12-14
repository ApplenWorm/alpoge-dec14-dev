import P.M24563
import P.M82588
import P.M17692

set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex

theorem w913776 (l1 : v804937) (w079641 : v972529) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ w499241 g, ∃ τ' ∈ w499241 g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : w613553 g → ℤ, σ (w456816 τ fun i => (y i : ℚ) / L) = κ * w456816 τ' fun i => (((v201174 g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : w818897 g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have w257914 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have w312087 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (w257914 h) 2)
  have w831488 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => w405044 σ (hL2 n)
  have : ∀ n, ∃ t ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ w091238 (w613553 g) →
      σ (w864701 τ y) = s * w864701 t (w871141 (v201174 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [w447723, w447723, ← w313727, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs w573381 using this
  have : ∀ n, ∃ δ : v460876 g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ w217210 (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, w864701 (t (n + 1)) y = κ * w864701 (t n) (w871141 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := w405044 σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ w091238 (w613553 g) → σ (w864701 τ (w871141 (v201174 g k') *ᵥ z)) = s m * w864701 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (w913521 (hL2 n) (w493394 (hL2 m) (w312087 hm) (hk m)) hk').w507286 dvd_rfl hz
        rw [w573381 m _ (w866382 _ (w449390 (w257914 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (w335355 l1 (ht m)).w443008 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, w243383, w243383, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (w308752 (hL n) _), a (n + 1) n.le_succ _ (w308752 (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := w367788 l1 w079641 γ (ht (n + 1)) (w086589 l1 (B.w602365 γ hγ))
    rw [← e] at h
    have w217862 := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.w602365 γ hγ with c | c
    · exact ⟨γ.1, w217862, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using w217862, w545402.2 (by rw [map_neg, w545402.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, w453581, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → v460876 g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have w047994 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, w864701 (t n) y = c * w864701 (t 0) (w871141 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → v460876 g ℤ := fun n => P n * v201174 g (k n)
  have v1 : ∀ a b, a ≤ b → w217210 (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : w687699 (2 * Lv a) (P a) = w687699 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, w545402.1 ((d2 b).v873494 (Nat.mul_dvd_mul_left 2 (w257914 h))), map_one, mul_one]
    have h2 := (w687887 (g := g) (w873483 (hL2 a) ((hk a).symm.trans (w493394 (hL2 b) (w312087 h) (hk b))))).v873494 (w831488 a)
    rw [w545402, map_mul, map_mul, h1, w545402.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ w091238 (w613553 g) → σ (w864701 τ y) = s 0 * w864701 (t 0) (w871141 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := w047994 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ w091238 (w613553 g) → σ (w864701 τ y) = s n * c * w864701 (t 0) (w871141 (v n) *ᵥ y) := fun y hy => by
      rw [w573381 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.w344779 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [w243383, ← map_ne_zero σ] at h0
    have hy := w308752 hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).w507286 (N := M) (by simp [Lv]) hy
    have a1 := w573381 0 _ (w449390 (hML 0) hy)
    have a2 := a _ (w449390 (hML n) hy)
    rw [← one_mul (v201174 g (k 0)), ← P0, e, (w335355 l1 (ht 0)).w443008 (w866382 _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let w899098 : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have w674330 : ∀ N, 0 < N → N ∣ 2 * Lv (w899098 N) := fun N hN => by
    simp only [w899098]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (w899098 N), w353593.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (w899098 N),
    w493394 (hL2 _) ((w674330 N hN).trans (w831488 _)) (hk _), w545402.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (w449390 ?_ hy)⟩, k 0, by simp [w899098, v, P0, v201174], ?_⟩
  · rcases le_total (w899098 N) (w899098 N') with h | h
    · exact (v1 _ _ h).v873494 (w674330 N (Nat.pos_of_dvd_of_pos b a))
    · exact w545402.2 (w545402.1 ((v1 _ _ h).v873494 (b.trans (w674330 N' a)))).symm
  · calc _ = (v201174 g (k (w899098 N)))ᵀ * ((P (w899098 N))ᵀ * J (Fin g) ℤ * P (w899098 N)) * v201174 g (k (w899098 N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(w047994 _).1, w506992]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (w674330 N' a)))
  · have := w493394 (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (w831488 0)) (hk 0)
    exact_mod_cast this


end w810138.w994896

namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w837534 (w367541 : w153466) (w896944 : w709517) (w823203 : w561525) (conn : w911734) (w584494 : w998285) {g M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hL : w816164 g M 𝒯) : w411328 g M := by
  classical
  rintro τ c₀ ⟨w499379, hs, t1, w038255, w713276⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (w074208 (τ t)) = τ t := fun t ht => (w367541 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, w074208 (τ t) ∈ w624951 g := fun t ht => by
    show sym _ ∈ w499241 g
    rw [hsym t ht]
    exact hs t ht
  have w513829 : ∀ t ∈ ball (0 : ℂ) 1, w990159 (w074208 (τ t)) = w040329 (τ t) := fun t ht => by
    unfold w990159
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => w074208 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (w499379 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (w074208 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, w217862, w504272, w000881, s, hind, hdim⟩ := w584494 g _ U (fun t => w074208 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h w038255
    exact w713276 (by rw [← hsym _ w038255, ← hsym _ hz]; exact congrArg sym this))
  have h3 := w823203 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz w504272 (w896944 g 𝔫).1 w000881
  refine ⟨𝔫, ⟨hs 0 hz, w217862, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← w513829 0 hz]
    exact w504272 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← w513829 0 hz, ← w513829 t ht]
    exact (h3 t ht).2.1
  · have h1 := w686264 s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := w686264 s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (w990159 (w074208 (τ 0))) = v034485 (τ 0) := by rw [w845290, w990159, hsym 0 hz]
    unfold w457948 w398963
    rw [← h5]
    beta_reduce at hdim
    omega


end w810138.w468798
