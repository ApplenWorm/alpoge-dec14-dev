module

public import P.M50719
import P.M44361

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (w736210 : 0 < G)
include w736210

set_option linter.unusedSectionVars false

private theorem w722532 {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ w031738 F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (w646986 w736210 (Function.ne_iff.2 ⟨x, hx⟩) hr).w124557 w736210 hx

private theorem w922023 {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ w031738 F ℓ G (w857491 n S) y / n := by
  have hp : (w857491 n S fun v _ => x v) = S x ^ n := by simp [w857491]
  have := w722532 (F := F) (ℓ := ℓ) (y := y) w736210 (hp ▸ pow_ne_zero n hx : (w857491 n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem w860280 (h0 : S ≠ 0) : Subadditive fun n => w031738 F ℓ G (w857491 n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := w646986 (F := F) (ℓ := ℓ) (y := y) w736210 (w825182 h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := w646986 (F := F) (ℓ := ℓ) (y := y) w736210 (w825182 h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.w595371 w736210 hn).w925159 w736210 (w571527 S m n).1).w567185 w736210 (w825182 h0 _)]

private theorem w251027 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => w031738 F ℓ G (w857491 n S) y / n) atTop (𝓝 (v510590 F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => w031738 F ℓ G (w857491 n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (w922023 w736210 hx hn)
  convert (w860280 w736210 h0).tendsto_lim hb
  rw [v510590, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem w922645 (h0 : S ≠ 0) (h : v510590 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, w909609 F ℓ G y (w857491 n S) (n * a) := by
  filter_upwards [(w251027 w736210 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn w143865
  exact w646986 w736210 (w825182 h0 n) ((div_lt_iff₀' (by exact_mod_cast w143865)).1 hn)

theorem w856580 (h0 : S ≠ 0) (h : v510590 F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ w909609 F ℓ G y (w857491 n S) (n * a) :=
  ((eventually_gt_atTop 0).and (w922645 w736210 h0 h)).exists

theorem w909609.w423824 {n : ℕ} (h : w909609 F ℓ G y (w857491 n S) r) (h0 : S ≠ 0) : n * v510590 F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [w857491] using h.w124557 w736210 (x := fun _ => Fin.elim0) (by simp [w857491])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact w922023 w736210 hx hk
  · exact div_le_div_of_nonneg_right (h.w567185 w736210 (w825182 h0 n)) n.cast_nonneg

theorem w909609.w799273 {n : ℕ} (h : w909609 F ℓ G y (w857491 n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    v510590 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.w423824 w736210 h0) (by exact_mod_cast hn)

private theorem v733743 (h : ∀ᶠ n : ℕ in atTop, w909609 F ℓ G y (w857491 n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, w909609 F ℓ G y (w857491 n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => w909609.w386860 (F := F) (ℓ := ℓ) (G := G) (y := y) (w857491 n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono w736210 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono w736210 (by linarith [le_max_right K 0])

private theorem w338954 {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), w909609 F ℓ G y (w857491 n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    w909609 F ℓ G y (w127807 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := w909609.w127807 w736210 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.w925159 w736210 (w356815.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [w127807, w127807, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [w857491, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem w818625 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → v510590 F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : v510590 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have w000881 (i : ι) : ∀ᶠ n : ℕ in atTop, w909609 F ℓ G y (w857491 n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show w857491 n (T i) = 0 from funext fun _ => by simp [w857491, hi, hn.ne']]
      exact w909609.v665726 _
    · exact w922645 w736210 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => v733743 w736210 (w000881 i)
  refine w266676.w043944 (c := ∑ i, K i) fun n => w909609.w423824 w736210 ?_ h0
  rw [show w857491 n (∑ i, T i) = ∑ u : Fin n → ι, w127807 fun k => T (u k) from
    funext fun z => by simp only [w857491, w127807, Finset.sum_apply, Fintype.prod_sum]]
  refine w909609.v078602 (fun u => w338954 w736210 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end w357961.v174784
