import P.M26430
import P.M44677
import P.M50120

noncomputable section

namespace w439130.w902588

open IntermediateField Module
open scoped NNReal Classical

namespace w173521

open Finset

variable {L K X : Type} [Field L] [Field K] [Algebra L K] [w030724 L K] [AddCommGroup X] [Module L X]
  [Module.Finite L X]

theorem v036057 (hC : w325526) (P : w877358 L K) (l : X →ₗ[L] K) (m : ℤ) (U : Submodule L X)
    (h : ∀ u ∈ U, P.v494659 m (l u)) (k : ℕ) :
    ∃ U' ≤ U, finrank L U ≤ finrank L U' + k ∧ ∀ u ∈ U', P.v494659 (m + k) (l u) := by
  induction k with
  | zero => exact ⟨U, le_rfl, le_rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨U', h1, h2, h3⟩ := ih
    have z0 := P.w211839 hC.w477299
    have w438876 : ∀ n : ℤ, P.v494659 n (P.v901826 ^ n) := fun n =>
      .inr (by rw [P.w674486 hC.w633397 z0, P.w768506 hC.w477299, mul_one])
    have reg : ∀ u : U', P.v494659 0 (l u * P.v901826 ^ (-(m + k))) := fun u =>
      add_neg_cancel (m + k) ▸ P.w058150 hC.w633397 (h3 u u.2) (w438876 _)
    let f : U' →ₗ[L] L := ⟨⟨fun u => P.val (l u * P.v901826 ^ (-(m + k))), fun u v => by
      rw [← P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (reg u) (reg v), ← add_mul, ← map_add]
      rfl⟩, fun c u => by
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]
      rw [Algebra.smul_def, mul_assoc, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526
        (P.w133803 hC.w041664 c) (reg u), P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]⟩
    refine ⟨(LinearMap.ker f).map U'.subtype, (Submodule.map_subtype_le _ _).trans h1, ?_, ?_⟩
    · have h4 := f.finrank_range_add_finrank_ker
      have h5 := (LinearMap.range f).finrank_le
      rw [finrank_self] at h5
      rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨u, hu, rfl⟩
      have h4 := P.w086193 hC.w701526 (reg u)
      rw [show P.val _ = 0 from hu, map_zero, sub_zero] at h4
      have h5 := P.w058150 hC.w633397 h4 (w438876 (m + k))
      rw [mul_assoc, ← zpow_add₀ z0, neg_add_cancel, zpow_zero, mul_one] at h5
      exact P.w826404 (by push_cast; omega) h5

theorem w867326 (hC : w325526) {ι : Type} (P : ι → w877358 L K) (l : ι → X →ₗ[L] K) (m : ℤ) (k : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ u, (P i).v494659 m (l i u)) :
    ∃ U : Submodule L X, finrank L X ≤ finrank L U + ∑ i ∈ s, k i ∧ ∀ i ∈ s, ∀ u ∈ U, (P i).v494659 (m + k i) (l i u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨U', h3, h4, h5⟩ := v036057 hC (P i) (l i) m U (fun u _ => h i (mem_insert_self _ _) u) (k i)
    refine ⟨U', by rw [sum_insert hi]; omega, fun j hj u hu => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact h5 u hu
    · exact h2 j hj u (h3 hu)

theorem w576354 {Ω V : Type} [Field Ω] (b : Valuation Ω ℝ≥0)
    [AddCommGroup V] [Module Ω V] (h : w241710 Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : w430315 b ν fun i => ∑ j, g i j • e j) :
    w553964 (w907786 Ω ν e) = -w553964 (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.w267048 ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, w012748],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem w334433 {N : Type} [Field N] (b : Valuation N ℝ≥0) {r : ℕ} (h : w241710 N (Fin r → N) (Fin r → N) b)
    (μ : (Fin r → N) → ℝ≥0) (g : Matrix (Fin r) (Fin r) N) (hg : w430315 b μ g) :
    g.det ≠ 0 ∧ ∃ (l : Fin r → (Fin r → N) →ₗ[N] N) (c : Fin r → N), (∀ i, c i ≠ 0) ∧
      w553964 (b g.det) = ∑ i, w553964 (b (c i)) ∧ (∀ a s, (∀ i, b (a i) ≤ s) → ∀ i, b (l i a) ≤ s) ∧
      ∀ a s, (∀ i, b (l i a / c i) ≤ s) → μ a ≤ s := by
  have row : ∀ g : Matrix (Fin r) (Fin r) N, (fun i => ∑ j, g i j • (Pi.single j 1 : Fin r → N)) = g := fun g => by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  have dt : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, w430315 b μ g → g.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h.v548843)).ne_zero
  have w161593 : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, w430315 b μ g →
      w553964 (w907786 N μ fun j => Pi.single j 1) = -w553964 (b g.det) := fun k =>
    (w576354 b h (dt k) (by rwa [row])).1
  have sp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, w430315 b μ g → v885827 b μ ⊤ := fun k =>
    ⟨r, _, Submodule.eq_top_of_finrank_eq (by rw [v885827.v596929 k rfl]; simp), k⟩
  have w739279 : w430315 b (fun a => univ.sup fun i => b (a i)) (1 : Matrix (Fin r) (Fin r) N) := fun a => by
    simp [Finset.sum_apply, Matrix.one_apply]
  obtain ⟨r', f, c, f1, f2, w207706, -⟩ := h.common _ μ ⊤ (sp w739279) (sp hg)
  obtain rfl : r = r' := by simpa using v885827.v596929 f2 f1
  have c0 : ∀ i, c i ≠ 0 := fun i e => w207706.v548843.ne_zero i (by rw [e, zero_smul])
  let B := Basis.mk f2.v548843 f1.ge
  have hB : ∀ a, ∑ i, B.coord i a • f i = a := fun a => by simpa [B] using B.sum_repr a
  refine ⟨dt hg, B.coord, c, c0, ?_, fun a s ha i => ?_, fun a s ha => ?_⟩
  · have h1 := (w161593 hg).symm.trans (w161593 (g := .of fun i j => c i * Matrix.of f i j) w207706)
    have h2 := (w161593 w739279).symm.trans (w161593 (g := .of f) f2)
    rw [Matrix.det_mul_column, map_mul, map_prod, w309752 (prod_ne_zero_iff.2 fun i _ => b.ne_zero_iff.2 (c0 i))
      (b.ne_zero_iff.2 (dt (g := .of f) f2)), w158415 _ _ fun i _ => b.ne_zero_iff.2 (c0 i)] at h1
    rw [Matrix.det_one, map_one, w094607] at h2
    linarith
  · have := f2 fun i => B.coord i a
    rw [hB] at this
    exact ((le_sup (f := fun i => b (B.coord i a)) (mem_univ i)).trans_eq this.symm).trans
      (Finset.sup_le fun i _ => ha i)
  · have := w207706 fun i => B.coord i a / c i
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), hB] at this
    exact this.trans_le (Finset.sup_le fun i _ => ha i)

end w173521

set_option maxHeartbeats 800000 in
open w173521 Finset in
theorem w920007 : w031707 := by
  intro hN hM hC _ hB hL L Ω _ _ _ t hb N
  have w250711 := hM L Ω t hb
  obtain ⟨cur, π, πs, w298430, w771126, w424056, -⟩ := w250711.w683356 N
  have fin := N.2
  have w450000 : (0 : ℝ) < finrank L⟮t⟯ N.1 := Nat.cast_pos.2 finrank_pos
  refine ⟨(w236986 L N.1 + 1) / finrank L⟮t⟯ N.1, fun V _ _ ν r e w575353 li ⟨rat, w883369⟩ ad => ?_⟩
  obtain ⟨-, mv, -, w859732⟩ := hB L Ω t hb V V V ν r e ad li
  let B : w267866 L t → ℤ → ℝ≥0 := fun b m => ⟨Real.exp (-(m * b.v791575 N)), (Real.exp_pos _).le⟩
  have w635617 : ∀ b m, w553964 (B b m) = m * b.v791575 N := fun b m => by
    change -Real.log (Real.exp _) = _
    rw [Real.log_exp, neg_neg]
  have ge : ∀ (b : w267866 L t) m (x : N.1), (π b).v494659 m x ↔ b.1 x ≤ B b m := fun b m x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [w877358.v494659]
    have h1 : (0 : ℝ) < b.1 x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (b.1.ne_zero_iff.2 (by simpa using h)))
    rw [(π b).w428718 h, ← NNReal.coe_le_coe, show (B b m : ℝ) = Real.exp _ from rfl,
      ← Real.log_le_iff_le_exp h1, le_neg, ← w553964, w771126, mul_le_mul_iff_left₀ (w250711.w405995 N b).1, Int.cast_le]
  have comb : ∀ (a : Fin r → Ω) (g : Matrix (Fin r) (Fin r) Ω),
      ∑ i, a i • ∑ j, g i j • e j = ∑ j, (∑ i, a i * g i j) • e j := fun a g => by
    simp only [smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have loc : ∀ P : w877358 L N.1, ∃ (l : Fin r → (Fin r → N.1) →ₗ[N.1] N.1) (o : Fin r → ℤ),
      (∀ a m, (∀ i, P.v494659 m (a i)) → ∀ i, P.v494659 m (l i a)) ∧ ∀ b, π b = P →
        w553964 (w907786 Ω (ν b) e) = -(∑ i, o i : ℤ) * b.v791575 N ∧
        ∀ a m, (∀ i, P.v494659 (m + o i) (l i a)) → ν b (∑ i, (a i : Ω) • e i) ≤ B b m := fun P => by
    obtain ⟨b, rfl⟩ := πs P
    obtain ⟨g, g1, g2⟩ := w883369 b
    obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin r) (Fin r) N.1, (algebraMap N.1 Ω).mapMatrix g' = g :=
      ⟨fun i j => ⟨_, g1 i j⟩, rfl⟩
    obtain ⟨d0, l, c, c0, s1, s2, w624511⟩ := w334433 (b.1.comap (algebraMap N.1 Ω)) (hN _ _ _ _)
      (fun a => ν b (∑ i, (a i : Ω) • e i)) g fun a => by
        refine Eq.trans (congrArg (ν b) ?_) (g2 fun i => a i)
        rw [comb]
        simp [Finset.sum_apply]
    refine ⟨l, fun i => (π b).v121985 (c i), fun a m h i => (ge _ _ _).2 (s2 a _ (fun i => (ge _ _ _).1 (h i)) i),
      fun b' h => ?_⟩
    have w118672 := (w298430 b b').1 h.symm
    obtain ⟨γ, hγ⟩ := w250711.conj N b b' w118672
    have hu : b'.v791575 N = b.v791575 N := by
      obtain ⟨z, hz⟩ := hC.w477299 L N.1 (π b)
      simpa [h, hz] using (w771126 b' z).symm.trans ((congrArg w553964 (w118672 z z.2).symm).trans (w771126 b z))
    refine ⟨?_, fun a m ha => ?_⟩
    · rw [(w576354 b'.1 (hN _ _ _ _) (g := (algebraMap N.1 Ω).mapMatrix g) (by
        rw [← RingHom.map_det]; exact (_root_.map_ne_zero _).2 d0) fun a => by
          rw [comb, rat γ b b' hγ]
          simp only [map_sum, map_mul, hγ (a _), RingHom.mapMatrix_apply, Matrix.map_apply, AlgEquiv.commutes]
          exact (congrArg (ν b) (comb _ _).symm).trans (g2 fun i => γ (a i))).1, ← RingHom.map_det, hu,
        Int.cast_sum, neg_mul, sum_mul]
      exact congrArg _ (((congrArg w553964 (w118672 _ g.det.2).symm).trans s1).trans (sum_congr rfl fun i _ => w771126 b _))
    · rw [rat γ b b' hγ, show B b' m = B b m from NNReal.eq (congrArg (fun x => Real.exp (-(m * x))) hu)]
      refine (le_of_eq (congrArg (ν b) (sum_congr rfl fun i _ => congrArg (· • e i) (γ.commutes (a i))))).trans
        (w624511 a _ fun i => (ge b m (l i a / c i)).1 ?_)
      simpa [div_eq_mul_inv] using (π b).w058150 hC.w633397 (ha i) (.inr ((π b).w926864 hC.w633397 (c0 i)).ge)
  choose l o l1 w079641 using loc
  obtain ⟨s, hs⟩ := w250711.finite N _ w859732
  obtain ⟨P₀⟩ := (hC.w807625 L N.1).nonempty
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset (w877358 L N.1), P₀ ∈ S ∧ ∀ b, π b ∉ S → w430315 b.1 (ν b) e :=
    ⟨insert P₀ (s.image π), mem_insert_self _ _, fun b h => (hs b).resolve_right fun ⟨b', h1, h2⟩ =>
      h (mem_insert_of_mem (mem_image.2 ⟨b', h1, ((w298430 b b').2 h2).symm⟩))⟩
  have ind : ∀ {R : Type} [AddCommMonoid R] (f : w877358 L N.1 → R) P,
      (∑ Q ∈ S, Finsupp.single Q (f Q)) P = if P ∈ S then f P else 0 := fun f P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have tot : ∀ {R : Type} [AddCommMonoid R] (f : w877358 L N.1 → R),
      (∑ Q ∈ S, Finsupp.single Q (f Q)).sum (fun _ x => x) = ∑ Q ∈ S, f Q := fun f => by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have dA : w180682 ν (.span Ω (Set.range e)) = -(∑ P ∈ S, ∑ i, o P i : ℤ) / finrank L⟮t⟯ N.1 := by
    rw [mv, Int.cast_sum, ← sum_neg_distrib, ← tot, ← (w424056 _).2]
    refine congrArg v463997 (funext fun b => ?_)
    rw [ind]
    split_ifs with h
    · exact (w079641 _ b rfl).1
    · simpa [Matrix.one_apply, w094607] using congrArg w553964 ((hN Ω V V b.1).w267048 _ _ _ 1 (S1 b h))
  generalize hD : ∑ P ∈ S, ∑ i, o P i = D at dA
  have r1 : (0 : ℤ) < r := by exact_mod_cast w575353
  have n1 := Int.mul_ediv_self_le (x := -D - r * w236986 L N.1) r1.ne'
  have w570428 := Int.lt_mul_ediv_self_add (x := -D - r * w236986 L N.1) r1
  generalize (-D - r * w236986 L N.1) / r = n at n1 w570428
  obtain ⟨c, c1, c2⟩ : ∃ c : ℤ, 2 * w236986 L N.1 ≤ c ∧
      ∀ p ∈ S ×ˢ univ, 0 ≤ c + (Finsupp.single P₀ n p.1 + o p.1 p.2) := by
    obtain ⟨c, hc⟩ := ((S ×ˢ univ).image fun p => -(Finsupp.single P₀ n p.1 + o p.1 p.2)).exists_le
    exact ⟨max _ c, le_max_left _ _, fun p hp => by have := hc _ (mem_image_of_mem _ hp); omega⟩
  let E : v211053 L N.1 := ∑ Q ∈ S, .single Q c
  have w544493 : E.v957260 = S.card * c := (tot _).trans (by simp)
  have w649985 : (1 : ℤ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨_, S0⟩
  have rk := hC.w556807 L N.1 E (by nlinarith)
  have := hC.w581873 L N.1 E
  have : Module.Free L (w169090 L E) := .of_divisionRing L _
  have mem : ∀ (u : Fin r → w169090 L E) i (P : w877358 L N.1), P.v494659 (-if P ∈ S then c else 0) (u i).1 := fun u i P =>
    ind (fun _ => c) P ▸ (hC.w335429 _ _ _ _).1 (u i).2 P
  obtain ⟨U, u1, w780697⟩ := w867326 hC (X := Fin r → w169090 L E) (fun p : w877358 L N.1 × Fin r => p.1)
    (fun p => (l p.1 p.2).restrictScalars L ∘ₗ (w169090 L E).subtype.compLeft (Fin r)) (-c)
    (fun p => (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat) (S ×ˢ univ) fun p hp u =>
      l1 _ _ _ (fun i => by simpa [(mem_product.1 hp).1] using mem u i p.1) _
  have w361913 : ((∑ p ∈ S ×ˢ univ, (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat : ℕ) : ℤ) =
      r * (S.card * c) + r * n + D := by
    rw [Nat.cast_sum, sum_congr rfl fun p hp => Int.toNat_of_nonneg (c2 p hp), sum_product, ← hD]
    simp [sum_add_distrib, Finsupp.single_apply, S0]
    ring
  obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot, zero_add, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_le (α := ℤ), w361913, Nat.cast_mul, rk, w544493] at u1
    linarith)
  have m : ∑ i, ((u i).1 : Ω) • e i ∈ Submodule.span Ω (Set.range e) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have z : ∑ i, ((u i).1 : Ω) • e i ≠ 0 := fun h => u0 (funext fun i => by
    simpa using Fintype.linearIndependent_iff.1 li _ h i)
  obtain ⟨s1, m1⟩ := w424056 (.single P₀ n)
  refine ⟨_, m, z, le_trans ?_ (w250711.w327158.mono w250711.both s1 (hL L Ω t hb V V V ν _ _ ad m z).1 fun b => ?_)⟩
  · have r2 : (0 : ℝ) < r := by exact_mod_cast w575353
    have w074350 : (-D - r * w236986 L N.1 : ℝ) < r * n + r := by exact_mod_cast w570428
    rw [m1, dA, Finsupp.sum_single_index rfl, div_right_comm, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((div_le_iff₀ r2).2 ?_)) w450000.le
    linarith
  · have pos : 0 < ν b (∑ i, ((u i).1 : Ω) • e i) := pos_iff_ne_zero.2 fun h => z (by
      obtain ⟨r', f, f1, f2⟩ := ad.1 b
      obtain ⟨a, ha⟩ := w430315.v361618 _ (f1.ge m)
      have := ((f2 a).symm.trans (congrArg (ν b) ha.symm)).trans h
      rw [ha]
      exact sum_eq_zero fun i _ => by
        rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul])
    refine le_trans (le_of_eq ?_) (w599189 pos (y := B b (Finsupp.single P₀ n (π b))) ?_)
    · simp [w635617, Finsupp.single_apply]
    by_cases h : π b ∈ S
    · refine (w079641 _ b rfl).2 (fun i => (u i).1) _ fun i => ?_
      have h1 := mem_product.2 (show (π b, i).1 ∈ S ∧ (π b, i).2 ∈ univ from ⟨h, mem_univ i⟩)
      have := w780697 _ h1 u hu
      rwa [Int.toNat_of_nonneg (c2 _ h1), neg_add_cancel_left] at this
    · rw [S1 b h, Finsupp.single_eq_of_ne (show π b ≠ P₀ from fun e => h (e ▸ S0))]
      exact Finset.sup_le fun i _ => (ge _ _ _).1 (by simpa [h] using mem u i (π b))

end w439130.w902588
