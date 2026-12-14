import P.M21329
import P.M10743
import P.M48751

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Height w439130.V.w618655 w439130.v875870
open w439130.w966260.w930355 (v721114)

namespace w947183

private theorem w134446 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := v939105 z hx hi
  rw [mul_inv_cancel₀ h0, v511997] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem v201910 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem w922763 (a : ℕ) : 1 ≤ w353121 a 2 ∧ w353121 a 2 + w353121 a 2 + 1 ≤ w353121 a 3 := by
  unfold w353121
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem w366423 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.w131981 a X L k) (hL : L ≤ L') (hc : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H w713276 hS => hH H w713276 ⟨hS.1.trans (w666759 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (w666759 hc))

private theorem w564911 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : w693344 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold w693344
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end w947183

open w947183 in
theorem w623228 : w947183 := by
  intro hPL w333706 w257914 w531083 e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨w009678, hc3⟩ := w922763 a
  have hsa : 𝒢.s ≤ a := hR.1
  have w043364 : 𝒢.w131981 a 2 L 2 :=
    w366423 hR le_rfl (by have := w220571 a (show 2 ≤ 3 by norm_num); omega)
  have w221876 : 𝒢.w131981 a 2 L 0 := w366423 hR le_rfl (by simp only [w231645]; omega)
  have w660723 : 𝒢.w131981 a 2 (L + w353121 a 2) 2 := w366423 hR (by omega) (by omega)
  have w887233 : 𝒢.w131981 a 2 (L + w353121 a 2 + w353121 a 2) 0 :=
    w366423 hR (by omega) (by simp only [w231645]; omega)
  have w522912 := w333706 F 𝒢 a 2 L
  have w283662 : ∀ i, 𝒢.w799124 2 L (𝒢.T i) := (w522912.2.1 le_rfl).2
  have w432260 : ∀ s i, 𝒢.w799124 2 L (𝒢.D s (𝒢.T i)) := (w522912.2.1 le_rfl).1.2
  have w146135 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have w332809 : ∀ s (f : 𝒢.K), 𝒢.w799124 2 L f → 𝒢.w799124 2 (L + w353121 a 2) (𝒢.D s f) :=
    fun s f hf => w522912.2.2.2.2.2.1 f (𝒢.D s) w043364 hf (w432260 s)
  have w724196 : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, v721114 2 (size (L + w353121 a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (w531083 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u w043364 𝒢.basis.1 w283662 (hreg u u.2) fun d hd => ?_
    rw [w522912.2.2.1 d]
    simp [hd]
  choose P w687772 w463814 w249372 using w724196
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact w146135 t
  have w107972 : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (w921950 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, v211985 P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (v211985 P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have w416390 : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (v211985 P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have w579418 : 𝒢.z.val 0 = 0 := v767216 𝒢.z
  have htan : v732650 (v211985 P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, w107972, w463814, w579418]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (v211985 P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, w416390 i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact w249372 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [w416390 l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (v211985 P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (v211985 P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, w107972]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := v201910 (𝒢.D s) g (P l)
      rw [w463814 l, map_zero, Fintype.sum_option] at hchain
      have w902343 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, w902343, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (w921950 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (w921950 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (w332809 s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [w579418, v854966 𝒢.z (mul_mem hA1 hDA) hA2, v939105 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(w687772 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (w687772 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | w137697
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U w201104 w171588 w906765 using hfr
  have w036682 : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), w693344 𝒢.D u ≠ 0 →
      w015344 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (w693344 𝒢.D u) ∧
        w015344 x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu w513829
    have w691848 : ∀ i, 𝒢.w799124 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply w513829
      unfold w693344
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.w799124 2 (L + 1) (u i)⁻¹ := fun i => (w522912.2.2.2.2.1 (u i) w221876 (w691848 i)).2
    have w135205 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (w522912.2.2.2.2.1 (u i) w221876 (w691848 i)).1 (hu0 i)
    have w575570 : ∀ b i, 𝒢.w799124 2 (L + w353121 a 2) (𝒢.D b (u i)) := fun b i => w332809 b _ (w691848 i)
    have w091560 : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (w575570 b i).1 (hinv i).1
    have heq : w015344 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (w693344 𝒢.D u) := by
      unfold w015344 w693344
      rw [(w722807 𝒢.z _ w091560).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [v939105 𝒢.z (w575570 b i).1 (hinv i).1, w134446 𝒢.z (w691848 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have w557112 := (w257914 F 𝒢 a 2 (L + w353121 a 2) w660723).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => w575570 b i
    have hJ' := w513829
    rw [w564911] at hJ'
    have w090100 : 𝒢.z.val M.det ≠ 0 :=
      ((w333706 F 𝒢 a 2 (L + w353121 a 2 + w353121 a 2)).2.2.2.2.1 _ w887233 w557112.1).1 (left_ne_zero_of_mul hJ')
    have w728137 := w427006 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, w564911, v939105 𝒢.z w557112.1.1 w728137.1, w728137.2]
    refine mul_ne_zero w090100 (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [w134446 𝒢.z (w691848 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (w135205 i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // w015344 x v I ≠ 0}
  let c : w877358 F → B := fun w => ⟨fun t => .inr ⟨U w t, w201104 w t⟩, (w036682 (U w) (w201104 w) (w171588 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold w015344
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := w293026.w662616 hPL (fun I : B => w015344 x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := w906765 w
      rw [← (w036682 (U w) (w201104 w) (w171588 w)).1] at h
      exact h
  have hF := w137697 (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have w596599 : w449595 (fun I : B => w015344 x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = w449595 (w015344 x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end w439130.V.w121505
