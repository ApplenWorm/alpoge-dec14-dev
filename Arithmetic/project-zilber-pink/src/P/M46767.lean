module

public import P.M50719
import P.M44361

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (w736210 : 0 < G)
include w736210

set_option linter.unusedSectionVars false

private theorem v832321 (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = w031738 F ℓ G (w857491 n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (w646986 w736210 (w825182 h0 n) hr).w124557 w736210 (x := fun v _ => x v)
    (by simpa [w857491] using pow_ne_zero n hx)
  simp [w857491, padicValRat.pow] at this
  linarith

private theorem w860280 (h0 : S ≠ 0) : Subadditive fun n => w031738 F ℓ G (w857491 n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => w646986 w736210 (F := F) (ℓ := ℓ) (y := y) (w825182 h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).w595371 w736210 (h n)).w925159 w736210 (w571527 S m n).1).w567185 w736210 (w825182 h0 _)
  dsimp only
  linarith

private theorem w251027 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => w031738 F ℓ G (w857491 n S) y / n) atTop (𝓝 (v510590 F ℓ G S y)) := by
  have hs := w860280 w736210 (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := v832321 w736210 (F := F) (ℓ := ℓ) (y := y) h0
  rw [show v510590 F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold v510590; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem w922645 (h0 : S ≠ 0) (h : v510590 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, w909609 F ℓ G y (w857491 n S) (n * a) := by
  filter_upwards [(w251027 w736210 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn w143865
  rw [div_lt_iff₀ (by exact_mod_cast w143865), mul_comm] at hn
  exact w646986 w736210 (w825182 h0 n) hn

theorem w856580 (h0 : S ≠ 0) (h : v510590 F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ w909609 F ℓ G y (w857491 n S) (n * a) :=
  ((eventually_gt_atTop 0).and (w922645 w736210 h0 h)).exists

theorem w909609.w423824 {n : ℕ} (h : w909609 F ℓ G y (w857491 n S) r) (h0 : S ≠ 0) :
    n * v510590 F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [w857491] using h.w124557 w736210 (x := fun _ i => i.elim0) (by simp [w857491])
  · have h1 : v510590 F ℓ G S y ≤ w031738 F ℓ G (w857491 n S) y / n := csInf_le (v832321 w736210 h0) ⟨n, hn, rfl⟩
    have h2 := h.w567185 w736210 (w825182 h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem w909609.w799273 {n : ℕ} (h : w909609 F ℓ G y (w857491 n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    v510590 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.w423824 w736210 h0) (by exact_mod_cast hn)

private theorem v733743 (h : ∀ᶠ n : ℕ in atTop, w909609 F ℓ G y (w857491 n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, w909609 F ℓ G y (w857491 n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => w909609.w386860 (F := F) (ℓ := ℓ) (G := G) (y := y) (w857491 n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono w736210 (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono w736210 (by linarith [le_max_right K 0])

private theorem w338954 {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), w909609 F ℓ G y (w857491 n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : w909609 F ℓ G y (w127807 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := w909609.w127807 w736210 fun i => h i (Fintype.card {k // u k = i})
  refine (hK.w925159 w736210 (w356815.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono w736210 ?_
  · simp only [w127807, w857491]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem w818625 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → v510590 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    v510590 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, w909609 F ℓ G y (w857491 n (T i)) (n * (s + ε) + K) := fun i => by
    refine v733743 w736210 ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show w857491 n (T i) = 0 from funext fun z => by simp [w857491, hi, hn.ne']]
      exact w909609.v665726 _
    · exact w922645 w736210 hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, w909609 F ℓ G y (w857491 n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show w857491 n (∑ i, T i) = ∑ u : Fin n → ι, w127807 fun k => T (u k) from
      funext fun z => by simp [w857491, w127807, Fintype.prod_sum]]
    refine w909609.v078602 (fun u => w338954 w736210 hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ w736210.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact w266676.w043944 (c := ∑ i, K i) fun n => by linarith [(hw n).w423824 w736210 h0]

end w357961.v174784
