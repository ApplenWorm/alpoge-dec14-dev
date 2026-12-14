module
public import P.M50558
public import P.M18810
public import P.M35106
public import P.M11484
public import P.M67382
public import P.M99622
public import P.M44270

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

def w211686 {κ : ℕ} (w499190 : ℝ≥0) (𝒥 : Set ℝ) (Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  v812354 p (w747023 p) (fun x => w381257 Finset.univ fun k : Fin κ =>
    w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (v253188 (w812163 p x))) (v617641.v500975 p (some 0))

theorem w292746 (hW : w883580.w356041) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (w747821 : 20 / ε < p) {w499190 : ℝ≥0} (w378092 : 1 ≤ w499190)
    {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * w499190) (w499190 : ℝ) ⊆ 𝒥) (w743437 : 𝒥 ⊆ v383305 p)
    {sg : w228079 r} (hsg : w192414 n sg) (w254759 : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((w499190 : ℝ) / 2) w499190 → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * w499190) ((w499190 : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : v050344 Z x')
    (hx' : ∀ t : w228079 r, w192414 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : v617641,
      w530770 (w211686 S w499190 𝒥 Z) (w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u) -
               w499190 * r * κ * w790473 p n t ≤
        w530770 x' (w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u)) :
    κ * (w625294 r : ℝ) * w499190 * (w868153 - ε) ≤
      w530770 x' (w381257 Finset.univ fun k : Fin κ => w497057 S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have w935540 : (1 : ℝ) ≤ w499190 := by exact_mod_cast w378092
  have w971519 : (0 : ℝ) < w499190 := by linarith
  obtain ⟨E, hmeas, hsum⟩ := w052702.w875087 hε w971519
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → w228079 r := fun e =>
    if e = one then w052702.w908245 r (w052702.w173384 ε w499190 e) else w052702.w573649 r (w052702.w173384 ε w499190 e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → w192414 n (w052702.w908245 r U) := fun U hU i =>
    w052702.w003311 (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → w192414 n (w052702.w573649 r U) := fun U hU _ =>
    w052702.w003311 hrn hU
  have w770148 : ∀ e, w192414 n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = w052702.w908245 r (w052702.w173384 ε w499190 e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = w052702.w573649 r (w052702.w173384 ε w499190 e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have w789783 : ∀ e, (κ : ℝ) * (w625294 r : ℝ) * w499190 * (∫ μ in w052702.w173384 ε w499190 e, v593690 (μ / w499190) / μ) ≤
      w530770 x' (w052702.w275559 S n (T e) Z (some 0)) := by
    intro e
    have w399561 : ∀ i j μ, w052702.w908245 r (w052702.w173384 ε w499190 e) i j μ ≤ 1 := fun i j μ =>
      w052702.w700128 _ _ j μ
    by_cases he : e = one
    · have hT : T e = w052702.w908245 r (w052702.w173384 ε w499190 e) := if_pos he
      rw [hT]
      have w255330 : w052702.w173384 ε w499190 e ⊆ Set.Ioc ((w499190 : ℝ) / 2) w499190 := by
        rw [he]; exact w052702.w221184 w971519
      have h1 : (w499190 : ℝ) * r * κ * w790473 p n (w052702.w908245 r (w052702.w173384 ε w499190 e)) +
          κ * (w625294 r : ℝ) * w499190 * (∫ μ in w052702.w173384 ε w499190 e, v593690 (μ / w499190) / μ) ≤
          w530770 (w211686 S w499190 𝒥 Z) (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z (some 0)) :=
        w052702.w489245 S hW hp hrp hn hrn w512847 hε hε' w747821 w378092 w117811 hsub w743437 (hmeas e) w255330
          (fun μ hμ => hμ.2.2)
      have h2 : w530770 (w211686 S w499190 𝒥 Z) (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z (some 0)) -
          (w499190 : ℝ) * r * κ * w790473 p n (w052702.w908245 r (w052702.w173384 ε w499190 e)) ≤
          w530770 x' (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) w399561 (some 0)
      linarith
    · have hT : T e = w052702.w573649 r (w052702.w173384 ε w499190 e) := if_neg he
      rw [hT]
      have w101457 : w052702.w173384 ε w499190 e ⊆ Set.Ioc (ε * w499190) (2 / 5 * w499190) := w052702.w036982 w971519 he
      obtain ⟨t, ht⟩ := w052702.w000260 S hW hp hrp hn hrn w512847 hε hε' w747821 w378092 w117811 hsub w743437
        (hmeas e) w101457 (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (w499190 : ℝ) * r * κ * w790473 p n (w052702.w908245 r (w052702.w173384 ε w499190 e)) +
          κ * (w625294 r : ℝ) * w499190 * (∫ μ in w052702.w173384 ε w499190 e, v593690 (μ / w499190) / μ) ≤
          w530770 (w211686 S w499190 𝒥 Z) (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z t) := ht
      have h2 : w530770 (w211686 S w499190 𝒥 Z) (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z t) -
          (w499190 : ℝ) * r * κ * w790473 p n (w052702.w908245 r (w052702.w173384 ε w499190 e)) ≤
          w530770 x' (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z t) :=
        hx' _ (hH _ (hmeas e)) w399561 t
      have hle : ∀ i j μ, w052702.w908245 r (w052702.w173384 ε w499190 e) i j μ ≤ w883580.v108763 r (w052702.w173384 ε w499190 e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [w052702.w908245, w883580.v108763, ite_apply, h1, h2]
        · simp [w052702.w908245, w883580.v108763, ite_apply, h1]
      have h3 : w530770 x' (w052702.w275559 S n (w052702.w908245 r (w052702.w173384 ε w499190 e)) Z t) ≤
          w530770 x' (w052702.w275559 S n (w052702.w573649 r (w052702.w173384 ε w499190 e)) Z (some 0)) :=
        w052702.w019928 S w512847 (hH _ (hmeas e)) (w052702.w003311 hrn (hmeas e)) hle t w512847.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ v383305 p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have w579418 : ∀ e, e ≠ ev (μ / w499190) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ w052702.w173384 ε w499190 e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [w052702.w908245, w052702.w573649, w883580.v108763, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have w217363 : T (ev (μ / w499190)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ w052702.w173384 ε w499190 (ev (μ / w499190))
      · by_cases he : ev (μ / w499190) = one
        · have hT : T (ev (μ / w499190)) = w052702.w908245 r (w052702.w173384 ε w499190 (ev (μ / w499190))) := if_pos he
          rw [hT]
          have hs : w052702.w173384 ε w499190 (ev (μ / w499190)) ⊆ Set.Ioc ((w499190 : ℝ) / 2) w499190 := by
            rw [he]; exact w052702.w221184 w971519
          have hμ := hs hm
          simp only [w052702.w908245, w883580.v108763, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / w499190)) = w052702.w573649 r (w052702.w173384 ε w499190 (ev (μ / w499190))) := if_neg he
          rw [hT]
          have hs := w052702.w036982 (ε := ε) w971519 he hm
          have hμ : μ ∈ Set.Ioc (ε * w499190) ((w499190 : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [w052702.w573649, w883580.v108763, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [w052702.w908245, w052702.w573649, w883580.v108763, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / w499190)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / w499190)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => w579418 e he)
      _ ≤ sg i j μ := w217363
  have hsup := w052702.w934449 S w512847 E (t := T) (fun e _ => w770148 e) (some 0) x'
  have hmono := w052702.w358186 S w512847 (w052702.w693499 E (fun e _ => w770148 e)) hsg hab w512847.1 hfix
  have hI := w879971 hε
  have hc : (0 : ℝ) ≤ κ * (w625294 r : ℝ) * w499190 := by positivity
  have w139424 : ∑ e ∈ E, (κ : ℝ) * (w625294 r : ℝ) * w499190 * (∫ μ in w052702.w173384 ε w499190 e, v593690 (μ / w499190) / μ) ≤
      ∑ e ∈ E, w530770 x' (w052702.w275559 S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => w789783 e
  rw [← Finset.mul_sum, hsum] at w139424
  show _ ≤ w530770 x' (w052702.w275559 S n sg Z (some 0))
  calc (κ : ℝ) * (w625294 r : ℝ) * w499190 * (w868153 - ε) ≤ κ * (w625294 r : ℝ) * w499190 * ∫ x in Set.Ioc ε 1, v593690 x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := w139424
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end w920300.Filter
