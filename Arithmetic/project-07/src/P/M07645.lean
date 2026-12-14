module
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P}

private lemma w735457 (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma w264181 (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, v688224 P l j • Y.kernel (.inl j))) : p (Y.v798554 l n) := by
  unfold v938478.v798554
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma w020495 (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.v798554 l n ∈ S :=
  w264181 l n (p := (· ∈ S)) hst (fun q _ hg => w735457 S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma w295947 (𝒪 : w262670 Y) {p q : 𝓑.v185394 ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.w621610 q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.w658998 p)

private lemma w571480 (𝒪 : w262670 Y) (p q : 𝓑.v185394 ⊕ ι) :
    Y.v901826 p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.v901826 q * Y.kernel q = Y.v901826 q * (Y.kernel q - (Y.v901826 q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.w405222 q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.w486123 q) (𝒪.w912437 q)) (one_mem _)
  · exact mul_mem (𝒪.w486123 p) (w295947 𝒪 h)

private lemma w924163 (i : ι) : Y.pd (.inr i) (Y.v901826 (.inr i)) = -1 := by
  simp [v938478.v901826, Y.w286263, Y.w871231, P.w981607, 𝓑.w308399]

private lemma w584761 (i : ι) (j : 𝓑.v185394) : Y.pd (.inr i) (Y.v901826 (.inl j)) = 0 := by
  simp [v938478.v901826, Y.w286263, Y.w871231, P.w981607]

private lemma v520641 (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma w599748 (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.v901826 (.inr i))⁻¹ = n.factorial • (Y.v901826 (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      w924163]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma w210307 [CharZero k] (hF : w389901) (hG : w963766) :
    (Matrix.of fun j b => v821038 P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.v185394 ⊕ ι) 𝓑.v185394 P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma w100984 (l : ι) (j : 𝓑.v185394) :
    v688224 P l j = Matrix.vecMul (v821038 P (.inr l)) (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ j := by
  simp only [v688224, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [v239065, P.w981607, 𝓑.w308399]

private lemma w942748 [CharZero k] (hF : w389901) (hG : w963766) (l : ι) :
    ∑ j, v688224 P l j • v821038 P (.inl j) = v821038 P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (v821038 P (.inr l)) (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹)
      (Matrix.of fun j b => v821038 P (.inl j) b) = v821038 P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (w210307 hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, w100984, Finset.sum_apply]

private lemma w102894 {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.v185394 ⊕ ι → M)
    (r : 𝓑.v185394 ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma w418880 [CharZero k] (hF : w389901) (hG : w963766) (𝒪 : w262670 Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, v688224 P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.w602747 (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (v688224 P l j))
  rw [w102894, w102894] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (w942748 hF hG l).symm)

private lemma w057172 (𝒪 : w262670 Y) (l : ι) (n : ℕ) (i : ι) :
    Y.w178487 l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => w295947 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.v901826 (.inr l))⁻¹ - ∑ j, v688224 P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.w912437 _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.w050415 _ _ g hg) n
    have key : Y.w178487 l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, v688224 P l j • Y.kernel (.inl j) = A + (Y.v901826 (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [v938478.w178487, ↓reduceIte]
      unfold v938478.v798554
      rw [hs, v520641, w599748, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact w735457 _ _ hA
  · have e : Y.w178487 l n i = Y.v798554 l n := by simp [v938478.w178487, hl]
    rw [e]
    exact w020495 _ l n (fun f hf => 𝒪.w050415 _ _ f hf) (w295947 𝒪 (by simpa using hl)) hj

private lemma w553582 [CharZero k] (hF : w389901) (hG : w963766) (𝒪 : w262670 Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (w573381 : v ∉ Set.range 𝒪.pt) : Y.v798554 l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact w264181 l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.w050415 _ _ f hf)
      (fun q _ hg => w735457 _ q hg) (w418880 hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.w621610 p v (fun e => w573381 ⟨p, e.symm⟩) hinf
    exact w020495 _ l n (fun f hf => 𝒪.w050415 _ _ f hf) (hk _) (fun j => hk _)

private lemma w329351 (𝒪 : w262670 Y) (l : ι) (j : 𝓑.v185394) :
    Y.v798554 l 0 + v688224 P l j • (Y.v901826 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.v798554 l 0 + v688224 P l j • (Y.v901826 (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, v688224 P l j' • Y.kernel (.inl j') -
      v688224 P l j • (Y.kernel (.inl j) - (Y.v901826 (.inl j))⁻¹) := by
    simp only [v938478.v798554, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (w295947 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.w912437 _) _)
  exact w295947 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma w056939 (𝒪 : w262670 Y) (l : ι) (n : ℕ) (j : 𝓑.v185394) :
    Y.v901826 (.inl j) * Y.v798554 l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine w264181 l n (p := fun g => Y.v901826 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.v901826 (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.v901826 (.inl j) * g) := by
      rw [Derivation.leibniz, w584761, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.w050415 _ _ _ hg
  · rw [mul_smul_comm]
    exact w735457 _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (w571480 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (w571480 𝒪 _ _) _

private lemma w989539 (𝒪 : w262670 Y) (p : 𝓑.v185394 ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.v901826 p ^ k) / Y.v901826 p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have w713276 := 𝒪.w405222 p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have w727064 : PowerSeries.constantCoeff (𝒪.w488423 p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, w262670.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.v901826 p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ w727064
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.w486123 p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ w713276])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.w488423 p) hmul)
      simp only [map_mul, 𝒪.w090390, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [w262670.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := w989539 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.v901826 p ^ k) / Y.v901826 p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.v901826 p ^ k) / Y.v901826 p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.v901826 p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.v901826 p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.v901826 p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ w713276]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ w713276]
    rw [e]
    exact ih

private lemma w194868 (𝒪 : w262670 Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.v901826 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.v901826 (.inr i) ^ m * f) • (Y.v901826 (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have w713276 := 𝒪.w405222 (.inr i)
  have h := w989539 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.v901826 (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.v901826 (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.v901826 (.inr i) ^ k / Y.v901826 (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ w713276 hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m w713276), ← sub_div]
  simpa [a] using h

private lemma v536767 [CharZero k] (hF : w389901) (hG : w963766) (𝒪 : w262670 Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (w573381 : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.v901826 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (w660186 : ∀ i ∈ I, Y.v901826 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.v901826 (.inr i) ^ m * f) • Y.v798554 i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.v901826 (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.v798554 i n with hg
  have w937357 : ∀ i i' n, i' ≠ i → Y.v798554 i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.w178487 i' n i = Y.v798554 i' n := by simp [v938478.w178487, h]
    exact e ▸ w057172 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.v901826 (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.w178487 i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.v798554 i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [v938478.w178487, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (w194868 𝒪 i m f (w660186 i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (w057172 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (w937357 i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (w937357 i i' n (fun e => hi (e ▸ hi'))) _)
  have w247319 : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (w573381 v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (w553582 hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.v901826 (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (w056939 𝒪 i n j) _
  set r : 𝓑.v185394 → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.v901826 (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (w295947 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := w989539 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.v901826 (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.v901826 (.inl j) * g) •
            Y.v901826 (.inl j) ^ k) / Y.v901826 (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.v901826 (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have w713276 := 𝒪.w405222 (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ w713276, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.w912437 _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (w295947 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (w247319 l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.w621610 _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.w658998 p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [w102894, hlc, hh, add_sub_cancel]; exact w247319 _ hinf)
  have w619250 := (𝒪.w602747 (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [w102894, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (w247319 _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [w102894] at w619250
  simp only [map_sum, Finsupp.linearCombination_single] at w619250
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => v821038 P (.inl j) b) = 0 := by
      funext b
      have := congrFun w619250 b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (w210307 hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have w783857 : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← w783857, hg]
  abel

theorem w902293 : w367373 := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => w057172 𝒪 l n i, fun l n v w573381 => w553582 hF hG 𝒪 l n v w573381,
    fun l j => w329351 𝒪 l j, v536767 hF hG 𝒪⟩

end w387988.w897473
