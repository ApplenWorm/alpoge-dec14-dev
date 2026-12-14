module

public import P.M54853
public import P.M72296
public import P.M49599

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w550942
open w903466 w080701 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem w001125 : Injective (w910115 (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def v259673 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨w910115, w001125⟩

def w823154 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun w910115 v)

omit [NeZero p] in
@[simp] theorem w529930 {X : Type*} (z : ZMod p → X) (s : ZMod p) : w823154 z (w910115 s) = z s :=
  congrArg z (leftInverse_invFun w001125 s)

omit [NeZero p] in
theorem w572821 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ v259673 T, f v (w823154 z v) = ∑ t ∈ T, f (w910115 t) (z t) := by
  rw [v259673, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (w529930 z t)

variable {W : w080701.w630197 p}

def v539520 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := w926984 p (v259673 T) (w823154 z) (w910115 s)

omit [NeZero p] in
theorem w857473 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    w903466.w225675 (v539520 T z s) ≤ ∑ t ∈ T, w903466.w225675 (z t) :=
  (w575052 p _ _ _).trans_eq (w572821 T z fun _ => w903466.w225675)

omit [NeZero p] in
theorem w072376 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, w903466.w530770 (z t) u ≤ w903466.w530770 (v539520 T z s) u :=
  (w572821 T z fun _ x => w903466.w530770 x u).ge.trans (w269580 p _ _ _ u)

omit [NeZero p] in
theorem w436899 {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    v568159 p (fun v => w910115 (N v)) (fun v => z (N v)) (w910115 s) = v539520 (Finset.univ.map ⟨N, hN⟩) z s := by
  have w118672 : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => w910115 (N v)) = v259673 (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [v259673]
  rw [v568159, w118672 _, v539520]
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 w573381
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((w001125.comp hN).extend_apply _ _ t).trans (w529930 z _).symm

omit [NeZero p] in
theorem w624827 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).v463997 = 0 ∧ (r v).v463997 = 0 ∧ (q v).v463997 = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (w903466.w225675 (v539520 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • v539520 T' q v) * w903466.w225675 (v539520 T' q s) +
        ∑ t ∈ T', w903466.w530770 (q t) (r v)) -
      w903466.w225675 (v539520 T' q s) * (∑ t ∈ T', w903466.w225675 (q t) - w903466.w225675 (v539520 T' q s)) ≤
    w903466.w530770 (v539520 T (fun v => a v ⊞₂ r v) s) (v539520 T' q s) := by
  have := w229568 p W.mass (v259673 T) (v259673 T') ((Finset.disjoint_map _).2 hd) (by rwa [v259673, Finset.card_map])
    (w823154 a) (w823154 r) (w823154 q) (fun v => h0 _) ξ (by rwa [v259673, Finset.card_map]) (w910115 s)
  simp only [v259673, Finset.sum_map, Embedding.coeFn_mk, w529930] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : w080701.w090445 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ)
include hE

theorem w538123 (w w' : σ × Λ × Fin n → ℝ≥0) : w903466.w530770 (𝒥.comb E w) (𝒥.comb E w') = v489398 η w w' :=
  𝒥.gram E w w' hE

theorem w232714 (w : σ × Λ × Fin n → ℝ≥0) : w903466.w225675 (𝒥.comb E w) ^ 2 = v489398 η w w := by
  rw [← w206583, w538123 𝒥 hE]

theorem w319049 (h0 : 0 ≤ v489123 η) (h1 : v489123 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    w903466.w225675 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (w232714 𝒥 hE w ▸ w000174 h0 h1 w) (by positivity)

include w713276

theorem w152461 (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.w389865 l j (E α) (E γ) s = 𝒥.comb (v532100 E α γ s) (v054334 α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (v532100 E α γ s) ⟨_, inj⟩ (v054334 α γ l j) (w418397 hE w713276 s) fun q hq =>
    w867163 (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![w023032 E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [v532100]
    · simp [v532100, update_of_ne w713276.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [w983811 w713276, w117678, ite_and]
    · simp [w452358 w713276, w117678, ite_and]

theorem w021272 (hK : 𝒥.w576916) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (v532100 E α γ t) (v054334 α γ l j)
    w903466.w225675 (v539520 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * v489123 η -
      2 * T.card * lo η l * (v579514 η l - lo η l) + (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v539520 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (w644385 hE w713276) (by rwa [Finset.card_map])
  have w118672 : w926984 p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (v343061 p))
      (fun v => (lo η l).toNNReal • 𝒥.w389865 l j (E α) (E γ) (invFun (v343061 p) v)) (v343061 p s) = v539520 T q s := by
    rw [Finset.map_map]
    refine w771558 p _ _ _ _ fun v w573381 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 w573381
    refine Eq.trans ?_ (w529930 q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (v343061 p).injective]
    exact congrArg _ (w152461 𝒥 hE w713276 l j t)
  simp only [w118672, Finset.card_map, w152461 𝒥 hE w713276, mul_smul] at this
  exact this

theorem w152933 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ w938749 α γ R l m)
    (w221876 : w938749 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    w903466.w530770 (𝒥.comb (v532100 E α γ t) (v054334 α γ l j)) (𝒥.comb (v532100 E α γ v) R) = v489398 η (v054334 α γ l j) R := by
  rw [w249588 hE w713276 𝒥 h fun l m => w044556.1 (hR l m),
    w075341 hE w713276 𝒥 h fun l' m => w044556.1 (by rw [w088354 w713276]; positivity),
    w538123 𝒥 (w782082 hE w713276 h), w630301, w064809, w221876, zero_mul, sub_zero]

omit hE w713276 in
private theorem w580541 {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (w305340 : G ≤ k' * q)
    (w688451 : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left w305340 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem w534540 (hK : 𝒥.w576916) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ v579514 η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ w938749 α γ R l m)
    (w221876 : w938749 α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • v054334 α γ l j
    let h := v539520 T (fun v => 𝒥.comb (v532100 E α γ v) (c • P + R)) s
    T.card * v489398 η (c • P) (c • P + R) - c * (lo η l * (v579514 η l - lo η l)) -
      (T.card * (2 * (lo η l * (v579514 η l - lo η l)) + √(v579514 η l ^ 2 - lo η l ^ 2) * √(v489398 η P P)) +
        w903466.w225675 h * √(v579514 η l ^ 2 - lo η l ^ 2)) / T'.card ≤ w903466.w530770 h (𝒥.comb (v532100 E α γ s) (c • P)) := by
  intro P h
  have hL := w418397 hE w713276
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (v532100 E α γ t) P with hq
  have w983227 := fun t => w021272 𝒥 hE w713276 hK l j h3 t
  simp only [← 𝒥.w872667 _ _ _ (hL _)] at w983227
  simp only [𝒥.w872667 _ (T'.card : ℝ≥0) _ (hL _)] at w983227
  have w305471 : ∀ t, dist (v539520 T' q t) ((T'.card : ℝ≥0) • q t) = √(v579514 η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (w983227 t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, w903466.w225675 (q t) = √(v489398 η P P) := fun t => by
    rw [← w232714 𝒥 (hL t), Real.sqrt_sq (w603083 _)]
  have w717890 : √(v489398 η P P) ^ 2 = v489398 η P P := by rw [← size s, w232714 𝒥 (hL s)]
  have val : v489398 η P P = lo η l ^ 2 * (2 * j + 1) * v489123 η := by
    rw [w802858, w499464, w802858, w092861 w713276, hlo]
    ring
  have test := w624827 hd h3 (fun v => c • q v) (fun v => 𝒥.comb (v532100 E α γ v) R) q
    (fun v => ⟨𝒥.w872667 _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have w351979 : (fun v => c • q v ⊞₂ 𝒥.comb (v532100 E α γ v) R) = fun v => 𝒥.comb (v532100 E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.w952185 _ _ _ (hL v), 𝒥.w872667 _ _ _ (hL v)]
  have w161648 : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • v539520 T' q v) =
      c / T'.card * √(v579514 η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, w903466.v039638, dist_comm, w305471]
    rfl
  have w433116 : ∀ v ∈ T, ∑ t ∈ T', w903466.w530770 (q t) (𝒥.comb (v532100 E α γ v) R) = T'.card * v489398 η P R := by
    intro v w573381
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, w802858, ← w152933 𝒥 hE w713276 l j hR w221876 (hd.forall_ne_finset w573381 ht), ← w126598,
      ← 𝒥.w872667 _ _ _ (hL t)]
  have back : w903466.w530770 h (v539520 T' q s) ≤
      T'.card * w903466.w530770 h (q s) + w903466.w225675 h * √(v579514 η l ^ 2 - lo η l ^ 2) := by
    have := w000746 h (v539520 T' q s) ((T'.card : ℝ≥0) • q s)
    rw [w305471, w659468, NNReal.coe_natCast] at this
    linarith
  rw [w351979, Finset.sum_congr rfl fun v w573381 => by rw [w161648 v, w433116 v w573381]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : w903466.w225675 (v539520 T' q s) ≤ T'.card * √(v489398 η P P) := by simpa [size] using w857473 T' q s
  have := w580541 (A := lo η l * (v579514 η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (w603083 _) (w603083 h) bound
    (by rw [(w983227 s).1, w717890, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.w872667 _ _ _ (hL s), w659468, w802858, w499464, w436946, w802858,
    w499464 R]
  rwa [w717890] at this

theorem w280393 (hK : 𝒥.w576916) (hη : 0 < η) (w018422 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ v579514 η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ w938749 α γ R l m)
    (w221876 : w938749 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • v054334 α γ l j
    let h := v539520 T (fun v => 𝒥.comb (v532100 E α γ v) (c • P + R)) s
    T.card * v489398 η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * v489123 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / p ≤ w903466.w530770 h (𝒥.comb (v532100 E α γ s) (c • P)) := by
  intro P h
  have h0 := w970058 w018422 hl.1
  have h1 := w761320 hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := w603083 h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.w872667 _ _ _ (w418397 hE w713276 s), w659468, w802858]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have w755921 : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (w534540 𝒥 hE w713276 hK l j h0 h1 hc0 hc hR w221876 disjoint_compl_right (by omega) s)
  have deg : lo η l * (v579514 η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * v489123 η) :=
    (mul_le_mul_of_nonneg_left (w322425 hη w018422 hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (v579514 η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(v579514 η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(v489398 η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (w000174 (w837667 hη w018422) (w935849 hη w018422) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (w248746 l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (v579514 η l - lo η l)) + √(v579514 η l ^ 2 - lo η l ^ 2) * √(v489398 η P P)) +
      w903466.w225675 h * √(v579514 η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + w903466.w225675 h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left w755921 num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end w357961.w075803.w550942
