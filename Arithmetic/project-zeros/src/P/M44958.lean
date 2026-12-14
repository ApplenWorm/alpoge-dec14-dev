module
public import P.M18843
public import P.M58991
public import P.M47483
public import P.M38995
public import P.M26905
public import P.M99878
public import P.M56139
public import P.M49428
public import P.M26432

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace w883580.Field.v690086.w778977
open w357961 w357961.w080701 w903466

theorem w909028 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [v556251.w972527] using v556251.w909028 (T := v.T) (ι := Unit)

theorem w691356 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [v556251.w972527] using v.T.w217317 Unit

theorem w669433 {𝔏 : Type} [w694147 𝔏] {z : w560912 𝔏} {φ : ℝ} (hz : w032032 z φ) : z.v804745 φ :=
  ⟨fun _ ha => hz.w818837 ha, hz.2⟩

theorem w324039 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {z : w560912 𝔏} {φ : ℝ} (hz : w032032 z φ) :
    (v.w893878 z).pt.1 ≤ v.T.w857491 (-φ) v.T.o := by
  refine v.w148507 (w669433 hz) (v.T.w366062 _ (w691356 v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.w422231, v556251.w831405]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.w199037 (z.step β) ≤ v.T.o := by simpa [v556251.w972527] using hp.2.1
    calc v.T.w857491 (-β) (v.w199037 (z.step β)) ≤ v.T.w857491 (-β) v.T.o :=
          (v556251.w369498 (-β) hp.1 (w909028 v)).2 ho
      _ ≤ v.T.w857491 (-φ) v.T.o := v556251.w884251 (by linarith) (w909028 v)

theorem w098179 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {z : w560912 𝔏} {φ δ : ℝ} (hz : w032032 z φ)
    (hδ : 0 < δ) : v.T.w857491 (φ + δ) v.T.o ≤ (v.w893878 (z.v189190 δ 0 hδ)).pt.1 := by
  have w215440 := v.w255624 _ (hz.w375817 hδ)
  have htop : (z.v189190 δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.v189190 hδ).w818837 le_rfl
  have := w215440.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.w557385, neg_neg] using this

theorem w033002 {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem w148112 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {z : w560912 𝔏} {φ ε : ℝ} (hz : w032032 z φ)
    (hε : 0 < ε) : v.T.w857491 (φ + ε) v.T.o ≤ (v.w893878 z).pt.1 := by
  set c : v.T.tow738040.L Unit := ⟨v.T.w857491 (φ + ε) v.T.o, v.T.w366062 _ (w691356 v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → w560912 𝔏 := fun k => z.v189190 (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => w919496.v560712 (v.w893878 (w k)).pt (v.w893878 z).pt) atTop (𝓝 0) := by
    have w359159 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have w974735 : Tendsto (fun k : ℕ => √(w529494.rank (v.T.tow738040.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using w359159.const_mul (√(w529494.rank (v.T.tow738040.L Unit)))
    refine squeeze_zero (fun k => w919496.w678893 _ _) (fun k => ?_) w974735
    refine (v887503.w836243 _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.w893878 (w k)) (v.w893878 z) ≤ dist (w k) z := by
          simpa using v.w905990.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(v296260 𝔏) := w560912.w756577 (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.w136977, Real.sqrt_one, mul_one]
  have w000881 : ∀ᶠ k : ℕ in atTop, c ≤ (v.w893878 (w k)).pt := by
    obtain ⟨K, hK⟩ := w033002 hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.w857491 (φ + ε) v.T.o ≤ (v.w893878 (w k)).pt.1
    exact (v556251.w884251 (by linarith [hK k hk]) (w909028 v)).trans (w098179 v hz (hδ k))
  exact w919496.w313745 (a := fun _ => c) (x := c)
    (by simpa [w919496.w445792] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim w000881

theorem w752831 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {z : w560912 𝔏} {φ : ℝ} (hz : w032032 z φ) :
    v.T.w857491 φ v.T.o ≤ (v.w893878 z).pt.1 := by
  have hN := (v.w893878 z).pt.2
  refine v556251.w604725 hN fun ε hε => ?_
  have hC : v.T.w857491 (φ + ε) v.T.o ∈ v.T.C Unit := v.T.w647272 _ _ (w909028 v)
  have h := (v556251.w369498 (-ε) hC (v.T.w455080 Unit hN)).2 (w148112 v hz hε)
  rwa [← v556251.w571527 _ _ (w909028 v), show -ε + (φ + ε) = φ by ring] at h

theorem w037378 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {y : w560912 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : w032032 y.w219048 φ) : v.T.v992012 (v.v885041 y).pt.1 φ :=
  ⟨w752831 v hy, w324039 v hy⟩

end w883580.Field.v690086.w778977
