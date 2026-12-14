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
theorem w001125 : Injective (w910115 (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def v259673 (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨w910115, w001125⟩

def w823154 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun w910115 v)

omit [NeZero p] in
@[simp] theorem w529930 {X : Type*} (z : ZMod p → X) (s : ZMod p) : w823154 z (w910115 s) = z s := by
  rw [w823154, Function.leftInverse_invFun (w001125 (p := p)) s]

omit [NeZero p] in
theorem w572821 {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ v259673 T, f v (w823154 z v) = ∑ t ∈ T, f (w910115 t) (z t) := by
  simp only [v259673, Finset.sum_map, Function.Embedding.coeFn_mk, w529930]

variable {W : w080701.w630197 p}

def v539520 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := w926984 p (v259673 T) (w823154 z) (w910115 s)

omit [NeZero p] in
theorem w857473 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    w903466.w225675 (v539520 T z s) ≤ ∑ t ∈ T, w903466.w225675 (z t) := by
  unfold v539520
  exact (w575052 p _ _ _).trans (w572821 T z fun _ x => w903466.w225675 x).le

omit [NeZero p] in
theorem w072376 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, w903466.w530770 (z t) u ≤ w903466.w530770 (v539520 T z s) u := by
  have hg := w518792 p (v259673 T) (w823154 z)
  have c := hg.le (w904492.w628217.w220534 _ u) (by unfold w904492.w628217.w106031; rw [w904492.w628217.w060490]; simp)
  rw [w904492.w628217.w915378] at c
  have f := w904492.w628217.w024730 (w904492.w628217.w220534 _ u) (v090231 p (v259673 T) (w823154 z)) (w910115 s)
  rw [w904492.w628217.w714518, w865830] at f
  have e : ∑ v ∈ v259673 T, w903466.w530770 (w823154 z v) u = ∑ t ∈ T, w903466.w530770 (z t) u :=
    w572821 T z fun _ x => w903466.w530770 x u
  have comm : w903466.w530770 u (v539520 T z s) = w903466.w530770 (v539520 T z s) u := by
    unfold w903466.w530770; rw [dist_comm]; ring
  unfold v539520 at comm ⊢
  linarith

omit [NeZero p] in
theorem w436899 {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    v568159 p (fun v => w910115 (N v)) (fun v => z (N v)) (w910115 s) = v539520 (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold v568159 v539520
  refine (w771558 p _ _ (w823154 z) _ fun v w573381 => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 w573381
    rw [w529930]
    exact (w001125.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [v259673]

omit [NeZero p] in
theorem w624827 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).v463997 = 0 ∧ (r v).v463997 = 0 ∧ (q v).v463997 = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (w903466.w225675 (v539520 T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • v539520 T' q v) * w903466.w225675 (v539520 T' q s) +
        ∑ t ∈ T', w903466.w530770 (q t) (r v)) -
      w903466.w225675 (v539520 T' q s) * (∑ t ∈ T', w903466.w225675 (q t) - w903466.w225675 (v539520 T' q s)) ≤
    w903466.w530770 (v539520 T (fun v => a v ⊞₂ r v) s) (v539520 T' q s) := by
  have key := w229568 p (M := W.M) W.2
    (v259673 T) (v259673 T') ((Finset.disjoint_map _).2 hd) (by rwa [v259673, Finset.card_map])
    (w823154 a) (w823154 r) (w823154 q) (fun v => h0 (invFun w910115 v)) ξ (by rwa [v259673, Finset.card_map]) (w910115 s)
  simp only [v539520, v259673, Finset.sum_map, Function.Embedding.coeFn_mk, w529930] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : w080701.w090445 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω δ => E δ ω) (w713276 : α ≠ γ)
include hE

theorem w538123 (w w' : σ × Λ × Fin n → ℝ≥0) : w903466.w530770 (𝒥.comb E w) (𝒥.comb E w') = v489398 η w w' := by
  exact 𝒥.gram E w w' hE

theorem w232714 (w : σ × Λ × Fin n → ℝ≥0) : w903466.w225675 (𝒥.comb E w) ^ 2 = v489398 η w w := by
  rw [← w538123 𝒥 hE w w]
  unfold w903466.w530770
  simp

theorem w319049 (h0 : 0 ≤ v489123 η) (h1 : v489123 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    w903466.w225675 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := w000174 h0 h1 w
  rw [← w232714 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include w713276

theorem w152461 (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.w389865 l j (E α) (E γ) s = 𝒥.comb (v532100 E α γ s) (v054334 α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [w713276.symm]⟩
  have i0 : i 0 = α := rfl
  have w674330 : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → v054334 α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact w867163 (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, w674330.trans h.symm⟩) l l' j k
  rw [𝒥.sub (v532100 E α γ s) i (v054334 α γ l j) (w418397 hE w713276 s) hz]
  dsimp only [w090445.w389865]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, v532100, w023032]
    · simp [w674330, v532100, update_of_ne w713276.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = v054334 α γ l j (α, l', m)
      rw [w983811 w713276]
      simp only [w117678, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = v054334 α γ l j (γ, l', m)
      rw [w452358 w713276]
      simp only [w117678]
      split_ifs <;> simp_all

theorem w021272 (hK : 𝒥.w576916) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (v532100 E α γ t) (v054334 α γ l j)
    w903466.w225675 (v539520 T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * v489123 η -
      2 * T.card * lo η l * (v579514 η l - lo η l) + (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v539520 T q s) ((T.card : ℝ≥0) • q s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (w644385 hE w713276) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have w428092 : N.map (v343061 p) = v259673 T := by
    rw [hN, Finset.map_map]
    rfl
  have key : w926984 p (N.map (v343061 p))
      (fun v => (lo η l).toNNReal • 𝒥.w389865 l j (E α) (E γ) (Function.invFun (v343061 p) v))
      (v343061 p (s : OnePoint (ZMod p))) = v539520 T q s := by
    rw [w428092]
    refine w771558 p _ _ _ _ fun v w573381 => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 w573381
    have ht : Function.invFun (v343061 p) (w910115 t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (v343061 p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, w529930, ht, w152461 𝒥 hE w713276, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, w152461 𝒥 hE w713276] at h2
  exact h2

theorem w152933 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ w938749 α γ R l m)
    (w221876 : w938749 α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    w903466.w530770 (𝒥.comb (v532100 E α γ t) (v054334 α γ l j)) (𝒥.comb (v532100 E α γ v) R) = v489398 η (v054334 α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      w499190 (fun i => v054334 α γ l j (γ, l', i)) m ≤ w499190 (fun i => v054334 α γ l j (α, l', i)) m := by
    intro l' m
    rw [← w044556, w088354 w713276]
    split_ifs <;> norm_num
  rw [w075341 hE w713276 𝒥 h hP, w630301,
    w249588 hE w713276 𝒥 h fun l' m => w044556.1 (hR l' m)]
  have key : w903466.w530770 (𝒥.comb (v629579 E α γ v t) (v054334 γ α l j)) (𝒥.comb (v629579 E α γ v t) R) =
      v489398 η (v054334 γ α l j) R := 𝒥.gram _ _ _ (w782082 hE w713276 h)
  rw [key, w064809, w221876, zero_mul, sub_zero]

theorem w280393 (hK : 𝒥.w576916) (hη : 0 < η) (w018422 : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ v579514 η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ w938749 α γ R l m)
    (w221876 : w938749 α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • v054334 α γ l j
    let h := v539520 T (fun v => 𝒥.comb (v532100 E α γ v) (c • P + R)) s
    T.card * v489398 η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * v489123 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / p ≤ w903466.w530770 h (𝒥.comb (v532100 E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := w970058 w018422 hl.1
  have w475534 : lo η l ≤ v579514 η l := w761320 hη hl.1
  have w807260 : 0 ≤ v489123 η := w837667 hη w018422
  have w655779 : v489123 η ≤ 1 := w935849 hη w018422
  have w328243 : v579514 η l - lo η l ≤ (1 + η) * lo η l * v489123 η := w322425 hη w018422 hl.1
  have hL : v579514 η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, w369767 fun ω δ => v532100 E α γ v δ ω := fun v => w418397 hE w713276 v
  set lo' : ℝ≥0 := (lo η l).toNNReal with w888618
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := v539520 T (fun v => 𝒥.comb (v532100 E α γ v) (c • lo' • v054334 α γ l j + R)) s with w162422
  have hH : 0 ≤ w903466.w225675 hC := w603083 _
  have w328220 : v489398 η (v054334 α γ l j) (v054334 α γ l j) = (2 * j + 1) * v489123 η := w092861 w713276 l j
  have w365541 : v489398 η (c • lo' • v054334 α γ l j) (c • lo' • v054334 α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * v489123 η) + v489398 η (v054334 α γ l j) R) := by
    rw [w802858, w802858, w499464, w436946, w802858, w802858,
      w499464 R, w328220, hlor]
    ring
  rw [w365541]
  rcases eq_or_ne c 0 with hc0 | w076920
  · subst hc0
    rw [𝒥.w872667 _ _ _ (hu s), w659468]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 hC * L) / p := by
      have : 0 < L := hlo.trans_le (w475534.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := w021272 𝒥 hE w713276 hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (v532100 E α γ t) (v054334 α γ l j) with hq
  have w681560 : ∀ t, q t = 𝒥.comb (v532100 E α γ t) (lo' • v054334 α γ l j) := fun t =>
    (𝒥.w872667 (v532100 E α γ t) lo' (v054334 α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with w902749
  have w393059 : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [w902749]
    exact_mod_cast this
  have w287166 : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [w902749]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 w076920
  have w652731 : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have w052339 : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with w705032
  have w577141 : (ξ : ℝ) = N / c := by rw [w705032, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [w577141, le_div_iff₀ w652731]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (v532100 E α γ v) (c • lo' • v054334 α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (v532100 E α γ v) R with hr
  have h0 : ∀ v, (a v).v463997 = 0 ∧ (r v).v463997 = 0 ∧ (q v).v463997 = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [w681560]; exact 𝒥.mean _ _ (hu v)⟩
  have test := w624827 hd h3 a r q h0 ξ hξ s
  have hh : hC = v539520 T (fun v => a v ⊞₂ r v) s := by
    rw [w162422]
    congr 1
    funext v
    exact 𝒥.w952185 _ _ _ (hu v)
  rw [← hh] at test
  set G := w903466.w225675 (v539520 T' q s) with w281082
  set D := dist (v539520 T' q s) ((T'.card : ℝ≥0) • q s) with w134855
  have w675665 : ∀ v, dist (v539520 T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (w021272 𝒥 hE w713276 hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [w681560]
    exact 𝒥.w872667 _ _ _ (hu v)
  have w672845 : ∀ v, dist (a v) (ξ⁻¹ • v539520 T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, w705032, inv_div, div_eq_mul_inv, ← smul_smul, w903466.v039638, ← w675665 v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ w052339 (q v)]
    rw [w903466.v039638, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', w903466.w530770 (q t) (r v) = N * (lo η l * v489398 η (v054334 α γ l j) R) := by
    intro v w573381
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * v489398 η (v054334 α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd w573381 (e ▸ ht)
    simp only [hq, hr]
    rw [w044525, w659468, w044525, w152933 𝒥 hE w713276 l j hR w221876 hvt, hlor]
  have hnq : ∀ t, w903466.w225675 (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * v489123 η) := fun t => by
    rw [w681560, w232714 𝒥 (hu t), w802858, w499464, w802858, w328220, hlor]
    ring
  have w709541 : ∀ t, w903466.w225675 (q t) = w903466.w225675 (q s) := fun t =>
    (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • v539520 T' q v) * G +
      ∑ t ∈ T', w903466.w530770 (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * v489398 η (v054334 α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v w573381 => by rw [w672845 v, hip v w573381]
  have hsq : ∑ t ∈ T', w903466.w225675 (q t) = N * w903466.w225675 (q s) := by
    rw [Finset.sum_congr rfl fun t _ => w709541 t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, w577141, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.w872667 _ _ _ (hu s), w659468, ← w681560 s]
  have hB := w366186 hC (v539520 T' q s) ((T'.card : ℝ≥0) • q s)
  rw [w659468, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← w134855] at hB'
  simp only [← w902749] at test hB'
  set H := w903466.w225675 hC
  set J := w903466.w530770 hC (q s)
  set I := w903466.w530770 hC (v539520 T' q s)
  set w770535 := w903466.w225675 (q s)
  set F := v489398 η (v054334 α γ l j) R
  have w736210 : 0 ≤ G := w603083 _
  have hD0 : 0 ≤ D := dist_nonneg
  have w474770 : 0 ≤ w770535 := w603083 _
  have w688451 := cn.1
  have w750152 := cn.2
  have w318129 : w770535 ^ 2 = lo η l ^ 2 * ((2 * j + 1) * v489123 η) := hnq s
  have w128625 : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := v489123 η
  set x := lo η l
  set y := v579514 η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ w128625.ne'
  have w114572 : 0 < N⁻¹ := inv_pos.2 w128625
  have w018517 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w058010 : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [w058010] at test
  clear_value G D H J I w770535 F w x y N
  have e1 : G * (N * w770535 - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have w456038 : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left w328243 (mul_nonneg w128625.le hlo.le)
    have w475049 : (N * w770535) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, w318129]
    linarith [sq_nonneg (N * w770535 - G), sq_nonneg D, cn.1, cn.2]
  have w262360 : 0 ≤ L := hlo.le.trans (w475534.trans hL)
  have hxL : x ≤ L := w475534.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) w262360
  have w819480 : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 w262360 two_ne_zero).1 w819480
  have w415678 : w770535 ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left w655779 (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : w770535 ^ 2 ≤ (n * L) ^ 2 := by rw [w318129]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ w474770 (mul_nonneg (Nat.cast_nonneg n) w262360) two_ne_zero).1 this
  have w456038 : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg w128625.le hlo.le) (sub_nonneg.2 w475534)
  have w475049 : (N * w770535) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, w318129]
  have w912953 : G ≤ N * w770535 + D := by
    have : G ^ 2 ≤ (N * w770535 + D) ^ 2 := by
      linarith only [cn.1, cn.2, w456038, w475049, mul_nonneg (mul_nonneg w128625.le w474770) hD0]
    exact (pow_le_pow_iff_left₀ w736210 (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have w694113 : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have w747348 : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 w475534) w262360
    have e := mul_le_mul_of_nonneg_left w912953 (mul_nonneg w114572.le hD0)
    have e' : N⁻¹ * D * (N * w770535 + D) = D * w770535 + N⁻¹ * D ^ 2 := by
      linear_combination (D * w770535) * hinv
    have w462446 : D * w770535 ≤ L * (n * L) := mul_le_mul hDL w415678 w474770 w262360
    have w810668 : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) w018517
    have w623347 : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 w475534))
        (mul_nonneg (mul_nonneg w114572.le hD0) w736210)
    have w355749 : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ w652731.le hc1
    have w331617 := mul_le_of_le_one_left w623347 w355749
    linarith only [w331617, w747348, e, e', w462446, w810668, w819480, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have w137746 : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have w214124 : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH w262360)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left w287166 w214124]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have w404670 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have w033666 := mul_le_mul_of_nonneg_left w694113 w404670
  have w574061 : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg w404670 (sq_nonneg _)) (mul_nonneg (sq_nonneg D) w114572.le)
  have w129781 : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have w047994 := mul_le_mul_of_nonneg_left e1 w652731.le
  have w260135 := mul_le_mul_of_nonneg_left hB' w652731.le
  have w645496 := mul_le_mul_of_nonneg_left test w652731.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [w047994, w260135, w645496, w129781, w033666, w574061, w137746, e2]
  exact le_of_mul_le_mul_left key w128625

end w357961.w075803.w550942
