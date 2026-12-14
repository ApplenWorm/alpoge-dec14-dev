module
public import P.M72403
public import P.M20082

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc.w371556
open Polynomial NumberField IsDedekindDomain w439130.w966260.Core

variable {L : Type} [Field L] [NumberField L] {w : w682678 L} {q : ℕ}

def w627995 (w : w682678 L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L (q : L) ^ N ≤ w.valuation L y

theorem w253138 (hq : Over w q) {M N : ℤ} (h : M ≤ N) : w.valuation L (q : L) ^ N ≤ w.valuation L (q : L) ^ M :=
  w383964 (w420050 hq) (w787358 hq).le h

theorem w627995.mono (hq : Over w q) {M N : ℤ} (h : M ≤ N) {y : L} (hy : w627995 w q M y) : w627995 w q N y :=
  (w253138 hq h).trans hy

theorem w627995.v915263 (hq : Over w q) {N : ℤ} {y : L} (hy : w627995 w q N y) : y ≠ 0 := by
  rintro rfl
  rw [w627995, map_zero, le_zero_iff] at hy
  exact zpow_ne_zero _ (w420050 hq) hy

theorem w627995.mul (hq : Over w q) {M N : ℤ} {x y : L} (hx : w627995 w q M x) (hy : w627995 w q N y) :
    w627995 w q (M + N) (x * y) := by
  rw [w627995, zpow_add₀ (w420050 hq), map_mul]
  exact mul_le_mul' hx hy

theorem w778540 (hq : Over w q) {K M N : ℤ} {e x c d : L} (h : x * c = d) (hc : w627995 w q K c)
    (hd : w961495 w q M d) (he : w961495 w q N e) (hK : K ≤ N + M) : w.valuation L (e * x) ≤ 1 := by
  refine w653064 w (hc.v915263 hq) h ?_
  rw [← map_mul]
  exact (v364476.1 ((he.mul hq hd).mono hq hK)).trans hc

theorem w338487 (hq : Over w q) {M N : ℤ} {e x : L} (he : w961495 w q N e) (hx : w961495 w q M x) (h : 0 ≤ N + M) :
    w.valuation L (e * x) ≤ 1 :=
  w000389.1 ((he.mul hq hx).mono hq h)

theorem w455236 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : w189047 L η ζ A E) (hq : Over w q) {k₁ k₂ a B G N : ℕ} {m : ℤ} (hT : T.v364617 k₁ k₂)
    (w305471 : A → Prop) (w040689 : ∀ i, E i → Prop) (w752278 : ∀ i x, w305471 x → w040689 i (T.s i x))
    (hN : G + 2 * B + 1 ≤ N) (hm : m ≤ B) (w125360 : ∀ i σ, w961495 w q 0 (T.w456816 i σ))
    (w358315 : ∀ i σ, (w040689 i σ → w.valuation L (T.ep' i σ) = 1) ∧
      (¬ w040689 i σ → w.valuation L (T.ep' i σ) = w.valuation L (q : L) ^ (B + 1)))
    (hz : ∀ i σ, (w040689 i σ → w961495 w q 0 (T.z i σ)) ∧ w961495 w q (-B) (T.z i σ))
    (hg : ∀ i σ, (w040689 i σ → w627995 w q a (T.g' i σ)) ∧ w627995 w q G (T.g' i σ))
    (hep : ∀ x, w961495 w q 0 (T.f670928 x) ∧ (¬ w305471 x → w961495 w q N (T.f670928 x)))
    (hy : ∀ j x, (w305471 x → w961495 w q 0 (T.y j x)) ∧ w961495 w q (-B) (T.y j x))
    (hbe : ∀ x, (w305471 x → w961495 w q m (T.be x)) ∧ w961495 w q (-B) (T.be x))
    (hvp : w961495 w q a T.vp) (hβ : w627995 w q m (T.β * T.vp ^ (k₁ + 1))) (hsum : w627995 w q a (∑ x, T.f670928 x ^ k₂)) :
    ∀ t ∈ T.w382262, w961495 w q 0 t := by
  have one : w961495 w q 0 1 := w000389.2 (map_one _).le
  have w278090 : ∀ i σ, ¬ w040689 i σ → w961495 w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ h =>
    v364476.2 (by rw [(w358315 i σ).2 h, zpow_natCast])
  have unit : ∀ i σ, w040689 i σ → w627995 w q 0 (T.ep' i σ) := fun i σ h => by rw [w627995, (w358315 i σ).1 h, zpow_zero]
  have upper : ∀ i σ, w627995 w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ => by
    by_cases h : w040689 i σ
    · exact (unit i σ h).mono hq (by positivity)
    · rw [w627995, (w358315 i σ).2 h, zpow_natCast]
  refine fun t ht => w000389.2 (T.w455236 w (fun i σ => w000389.1 (w125360 i σ)) (fun i σ => ?_)
    (fun i σ => ?_) (fun j x => ?_) ?_ t ht)
  · by_cases h : w040689 i σ
    · exact ((w358315 i σ).1 h).le
    · exact w000389.1 ((w278090 i σ h).mono hq (by positivity))
  · by_cases h : w040689 i σ
    · exact w338487 hq (w000389.2 ((w358315 i σ).1 h).le) ((hz i σ).1 h) le_rfl
    · exact w338487 hq (w278090 i σ h) (hz i σ).2 (by omega)
  · have w396826 : T.w705934 x * (T.β * T.vp ^ (k₁ + 1)) = T.be x := by rw [← mul_assoc, hT.2.1]
    rcases j with j | j | ⟨j, i⟩
    · fin_cases j
      · exact w338487 hq (hep x).1 one le_rfl
      · exact w338487 hq (hep x).1 hvp (by omega)
      · by_cases h : w305471 x
        · exact w778540 hq w396826 hβ ((hbe x).1 h) (hep x).1            (by omega)
        · exact w778540 hq w396826 hβ (hbe x).2 ((hep x).2               h) (by omega)
    · by_cases h : w305471 x
      · exact w338487 hq (hep x).1 ((hy j x).1 h) le_rfl
      · exact w338487 hq ((hep x).2 h) (hy j x).2 (by omega)
    · fin_cases j
      · exact w338487 hq (hep x).1 (w125360 _ _) le_rfl
      · by_cases h : w305471 x
        · exact w778540 hq (hT.1 i x).1 ((hg _ _).1 (w752278             i x h)) hvp (hep x).1 (by omega)
        · exact w778540 hq (hT.1 i x).1 (hg _ _).2 hvp                   ((hep x).2 h) (by omega)
      · by_cases h : w305471 x
        · exact w778540 hq (hT.1 i x).2 ((unit _ _ (w752278              i x h)).mul hq ((hg _ _).1 (w752278 i x h))) hvp
            (hep x).1 (by omega)
        · exact w778540 hq (hT.1 i x).2 ((upper _ _).mul                 hq (hg _ _).2) hvp ((hep x).2 h) (by omega)
  · simpa using w778540 hq hT.2.2 hsum hvp one (by omega)

theorem w673445 (hq : Over w q) {A : Type} [Fintype A] (e : A → L) (w305471 : A → Prop) {a₀ : A} (h₀ : w305471 a₀)
    {δ a N k : ℕ} (hA : Fintype.card A ≤ δ) (hN : δ < N) (ha : δ ≤ a ∨ δ < q) (hk : 0 < k)
    (he : ∀ x, w961495 w q 0 (e x) ∧ (w305471 x → w961495 w q N (e x - 1)) ∧ (¬ w305471 x → w961495 w q N (e x))) :
    w627995 w q a (∑ x, e x ^ k) := by
  classical
  set c := (Finset.univ.filter w305471).card with hc
  have hc0 : 0 < c := Finset.card_pos.2 ⟨a₀, by simpa using h₀⟩
  have w163256 : c ≤ δ := (Finset.card_filter_le _ _).trans hA
  have hdvd : q ^ padicValNat q c ≤ c := Nat.le_of_dvd hc0 pow_padicValNat_dvd
  have w573381 : padicValNat q c < c := (Nat.lt_pow_self hq.1.one_lt).trans_le hdvd
  have hva : padicValNat q c ≤ a := by
    rcases ha with ha | ha
    · omega
    · by_contra h
      have := Nat.le_self_pow (n := padicValNat q c) (by omega) q
      omega
  have w107972 : w627995 w q (padicValNat q c) (c : L) := by
    rw [w627995, w656846 hq hc0.ne', zpow_natCast]
  have w220781 : w961495 w q N (∑ x, (e x ^ k - if w305471 x then 1 else 0)) := w961495.v078602 _ _ fun x _ => by
    split_ifs with h
    · exact w961495.v371914 hq (he x).1 ((he x).2.1 h) k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp : w961495 w q 0 (e x ^ k) := w000389.2 (by
        rw [map_pow]
        exact pow_le_one' (w000389.1 (he x).1) k)
      simpa [pow_succ] using hp.mul hq ((he x).2.2 h)
  have hsum : ∑ x, e x ^ k = (c : L) + ∑ x, (e x ^ k - if w305471 x then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, hc]
    ring
  rw [w627995, hsum, w058291 hq (by omega) w107972 w220781]
  exact w107972.mono hq (by omega)

theorem w158272 {ι : Type} (Φ : v996760 L ι) {i : ι} (h : Φ.w623087 w i) {N : ℤ} (P : ℚ[X]) (D : ℚ)
    (h₀ : w961495 w q N (aeval (Φ.ρ Φ.i₀) P / (D : L))) : w961495 w q N (aeval (Φ.ρ i) P / (D : L)) := by
  obtain ⟨γ, hγ, hi⟩ := h
  rw [← hi, w139688, ← w063658]
  exact (w961495.map hγ).2 h₀

theorem w009597 {ι : Type} (Φ : v996760 L ι) {i j : ι} (h : Φ.w623087 w i) (hj : j ≠ i) {N : ℤ} (P : ℚ[X])
    (h₀ : ∀ i, i ≠ Φ.i₀ → w627995 w q N (aeval (Φ.ρ Φ.i₀) P - aeval (Φ.ρ i) P)) :
    w627995 w q N (aeval (Φ.ρ i) P - aeval (Φ.ρ j) P) := by
  obtain ⟨γ, hγ, hi⟩ := h
  obtain ⟨l, hl⟩ := Φ.w006465 γ.symm j
  have hl' : γ (Φ.ρ l) = Φ.ρ j := by rw [← hl, AlgEquiv.apply_symm_apply]
  have w713276 : l ≠ Φ.i₀ := fun e => hj (Φ.inj (by rw [← hl', e, hi]))
  rw [w627995, ← hi, ← hl', w139688, w139688, ← map_sub, hγ]
  exact h₀ l w713276

theorem w369678 (hq : Over w q) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (i : ι) {K δ G : ℕ}
    (hδ : Fintype.card ι ≤ δ) (hG : δ * K ≤ G) (h : ∀ j, j ≠ i → w627995 w q K (f j)) :
    w627995 w q G (∏ j ∈ Finset.univ.erase i, f j) := by
  refine w627995.mono hq ?_ (w515797 w _ f _ K fun j hj => h j (Finset.ne_of_mem_erase hj))
  have : K * (Finset.univ.erase i).card ≤ G :=
    (Nat.mul_le_mul_left K (Finset.card_erase_le.trans hδ)).trans (mul_comm δ K ▸ hG)
  exact_mod_cast this

theorem w378867 {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) (n : ℕ → ℤ) (hq : Over w q) (hP : q ∈ Ps) :
    w.valuation L (algebraMap ℚ L (w054401 Ps n)) = w.valuation L (q : L) ^ n q := by
  rw [eq_ratCast, w339799 hq (w519455 (fun q hq => (hs q hq).ne_zero) n),
    w773330 hs n hP]

theorem w747053 {Ps : Finset ℕ} {B : ℕ → ℕ} {f : ℕ → ℝ} {K : ℝ} (h : ∀ q ∈ Ps, f q ≤ K * (B q + 1)) :
    ∑ q ∈ Ps, f q * Real.log q ≤ K * ∑ q ∈ Ps, (B q + 1) * Real.log q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h q hq) (Real.log_natCast_nonneg q)

theorem w918649 {Ps : Finset ℕ} {B N : ℕ → ℕ} {δ c : ℕ} (k₁ : ℕ) (hc : c ≤ δ)
    (hN : ∀ q, N q ≤ w791658 δ (B q)) {b : ℚ[X]}
    (hb : w384056 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * c * B q) * Real.log q + 2 * c + 2)) (k : ℕ) :
    Height.logHeight₁ (b.coeff k) ≤ w281057 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := w747053 (Ps := Ps) (B := B) (f := fun q => (N q : ℝ) + 4 * c * B q)
    (K := (8 * (δ + 1) ^ 5 : ℕ)) fun q _ => by
      have : N q + 4 * c * B q ≤ 8 * (δ + 1) ^ 5 * (B q + 1) :=
        (Nat.add_le_add (hN q) (by gcongr)).trans (w703766 δ (B q))
      exact_mod_cast this
  have h2 : 2 * c + 2 ≤ 8 * (δ + 1) ^ 5 := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (δ + 1)
    omega
  have h3 : 2 * (8 * (δ + 1) ^ 5) ≤ w281057 δ k₁ := by
    rw [w281057]
    nlinarith [Nat.zero_le ((δ + 1) ^ 5 * k₁), Nat.zero_le ((δ + 1) ^ 5)]
  have h2' : (2 * c + 2 : ℝ) ≤ (8 * (δ + 1) ^ 5 : ℕ) := by exact_mod_cast h2
  have w977972 : (2 * (8 * (δ + 1) ^ 5 : ℕ) : ℝ) ≤ w281057 δ k₁ := by exact_mod_cast h3
  have h4 : 0 ≤ 1 + ∑ q ∈ Ps, ((B q : ℝ) + 1) * Real.log q := by positivity
  have h5 := mul_le_mul_of_nonneg_right w977972 h4
  linarith [w370260 hb k]

theorem w725410 {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) {B : ℕ → ℕ} {n : ℕ → ℤ} {K : ℕ}
    (h : ∀ q ∈ Ps, |n q| ≤ K * (B q + 1)) :
    Height.logHeight₁ (w054401 Ps n) ≤ K * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := w747053 (Ps := Ps) (B := B) (f := fun q => |(n q : ℝ)|) (K := K) fun q hq => by
    exact_mod_cast h q hq
  linarith [w212829 (fun q hq => (hs q hq).ne_zero) n, Nat.cast_nonneg (α := ℝ) K]

theorem w062339 (δ k₁ : ℕ) (w598983 : Bool) : w046811 δ w598983 * (k₁ + 1) + 1 ≤ w281057 δ k₁ := by
  have h1 : w046811 δ w598983 ≤ (δ + 1) ^ 5 := by
    rw [w046811, pow_succ' _ 4]
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.le_succ δ), Nat.zero_le _]
  have h2 : 0 < (δ + 1) ^ 5 := by positivity
  rw [w281057]
  nlinarith [Nat.mul_le_mul_right (k₁ + 1) h1, Nat.zero_le ((δ + 1) ^ 5 * k₁)]

end w439130.w966260.Loc.w371556

open Polynomial NumberField w439130.w966260.Core w439130.w966260.Loc.w371556 in
theorem w439130.w966260.Loc.w286999 : w439130.w966260.Loc.w467736 := by
  intro _ _ _ _ w656390 w143018 w810842 w638245 δ k₁ k₂ hk₂
  refine ⟨w281057 δ k₁, ?_⟩
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ w598983 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ w598983 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ w046811 δ w598983 := by
    cases w598983
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [w046811, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ w046811 δ w598983 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true w598983 with hc | hc
    · exact Or.inl (by rw [w046811, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ w966308 δ (B q) := fun i q => by
    have := hE i
    rw [w966308]
    gcongr
  choose θ w794449 w196146 _ w368208 hθ using fun i => w668660 w143018 w656390 w638245 (S.w793438 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed w845982 he0 w681963 using fun i => w458745 w810842 w638245 (S.w793438 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => w673445 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.w199368 a₀).w623087 (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := w791658 δ (B q)) hA
    (by rw [w791658]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, w713276, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ w281057 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, w961495 (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.w199368 a₀).w623087 (w q) a → w961495 (w q) q (w791658 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.w199368 a₀).w623087 (w q) a → w961495 (w q) q (w791658 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := w304470 w810842 w638245 (S.w199368 a₀) Ps w B (fun q => w791658 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), w918649 k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).v915263 (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊w628036 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, w961495 (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : w627995 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [w627995, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := w959249 (h q hq).1 (h1.v915263 (h q hq).1)
    refine ⟨v364476.2 h2, w345346 (h q hq).1 (h1.v915263 (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (w318247 (w420050 (h q hq).1) (w787358 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (w046811 δ w598983 : ℤ) * (k₁ + 1) + 1 ≤ w281057 δ k₁ := by exact_mod_cast w062339 δ k₁ w598983
  have ha0 : (0 : ℤ) ≤ w046811 δ w598983 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ w046811 δ w598983 * k₁ := by positivity
  have w733795 : ∀ q, (B q : ℤ) ≤ w281057 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (w519455 (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, w054401 Ps fun _ => w046811 δ w598983, w054401 Ps fun q => m q - w046811 δ w598983 * (k₁ + 1),
    ⟨?_, w725410 hs fun q _ => ?_, w725410 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, w368208, he0, w713276⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(w794449 i).trans_le (by exact_mod_cast hE i), w918649 k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (w966308 δ (B q)) hδ
        rw [w791658]
        omega)) (w196146 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), w918649 k₁ (hE i) (fun q => by
        rw [w791658]
        omega) (w845982 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [w733795 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [w733795 q]
  · obtain ⟨hq', -, -, hb, w808970, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have w321072 : ∀ i σ, T.w456816 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have w902416 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have w337609 : ∀ i σ, T.z i σ = v (𝒞.w476996 i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have w404275 : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have w695403 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have w445233 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have w979494 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (w046811 δ w598983 : ℤ) :=
      f₂ ▸ w378867 hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - w046811 δ w598983 * (k₁ + 1)) :=
      f₃ ▸ w378867 hs _ hq' hq
    refine w455236 T hq' hT (a := w046811 δ w598983) (B := B q) (G := δ * w966308 δ (B q))
      (N := w791658 δ (B q)) (m := m q) ((S.w199368 a₀).w623087 (w q)) (fun i => (S.w793438 i (S.s i a₀)).w623087 (w q))
      (fun i a ha => by rw [f₁]; exact S.w716808 ha i) (by rw [w791658]; omega) (hm q hq).2.2
      (fun i σ => w321072 i σ ▸ (hθ i q hq).1 σ) (fun i σ => w902416 i σ ▸ w681963 i q hq σ)
      (fun i σ => w337609 i σ ▸ ⟨fun hn => w158272 _ hn _ _ (hz₀ i), w808970 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => w404275 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => w445233 j a ▸ ⟨fun hn => w158272 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => w695403 a ▸ ⟨fun hn => w158272 _ hn _ _ (hm q hq).1, (hb a).1⟩) (v364476.2 w979494.le) ?_ ?_
    · refine w369678 hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [w321072, w321072]
      exact w009597 _ hn hj _ (hθ i q hq).2.2
    · refine w369678 hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [w321072, w321072]
      exact (not_le.1 (mt v364476.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [w627995, map_mul, map_pow, w979494, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (w420050 hq')]
      exact w253138 hq' (by push_cast; omega)
    · simp only [w404275]
      exact psum e q hq (he q hq)
  · rw [w773330 hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (w628036 (w q) q (v 𝒞.be (S.Θ a₀)))]
