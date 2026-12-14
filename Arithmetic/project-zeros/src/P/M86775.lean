module
public import P.M92190
public import P.M60505
public import P.M52545
public import P.M01095
public import P.M90789
public import P.M81353

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w776022

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w761928.w297494

section w236623

theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun o ho => h o ho)

theorem w891172 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B := by
  unfold v780494
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem w820180 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, v780494 (A i) := by
  unfold v780494
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end w236623

section w673210

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ)

theorem w439772 {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem w303223 {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : w861512 e v z π = false) (q : ℕ) :
    ((((e.w381272 v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [w561867.w449472]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [w861512, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, w439772 _ hw.1 hw.2]

theorem w581928 : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem w462964 (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem w560479 [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : v527728 (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := w581928 e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => w462964 e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact w904530 f hsurj

end w673210


section w098394

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)

open Classical in
theorem w892586 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : w131897 → Box Q) (hB : w369767 B) (v : ℤ) {w003597 : ℝ}
    (w607588 : 0 < w003597) (w328243 : w152899 e Q (|v| * w003597) 1) {m : ℕ} [NeZero m] (E : σ → w131897 → ZMod m) {τ : ℝ}
    (hE : w098394 τ E (fun α => w136914 fun o => B o α)) :
    v780494 (fun o => (fun π => ((((w938815 e v B o π)).val : ℕ) : ZMod m)) ≠
             fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / w003597 + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((w938815 e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (w861512 e v (B o) π = true ∨
        (E (e.up π) o ≠ w398963 m (w136914 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ w398963 m (w136914 fun o => B o (e.lo π)) o)) := by
    intro o w713276
    by_contra w264725
    push_neg at w264725
    apply w713276
    funext π
    obtain ⟨hw, hu, hl⟩ := w264725 π (Finset.mem_univ _)
    have hw' : w861512 e v (B o) π = false := by simpa using hw
    show ((((e.w381272 v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [w303223 e v (B o) π hw' m, hu, hl]
    simp only [w398963, w136914]
    push_cast
    ring
  have hπ : ∀ π : Pl, v780494 (fun o => w861512 e v (B o) π = true ∨
      (E (e.up π) o ≠ w398963 m (w136914 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ w398963 m (w136914 fun o => B o (e.lo π)) o)) ≤
        1 / w003597 + 2 * τ := by
    intro π
    have h1 := w657795 e v hB w607588 w328243 π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := w891172 (fun o => E (e.up π) o ≠ w398963 m (w136914 fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ w398963 m (w136914 fun o => B o (e.lo π)) o)
    have h5 := w891172 (fun o => w861512 e v (B o) π = true)
      (fun o => E (e.up π) o ≠ w398963 m (w136914 fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ w398963 m (w136914 fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := w775159 hsub
    _ ≤ _ := w820180 _ _
    _ ≤ ∑ w423293 : Pl, (1 / w003597 + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w098394

section Target

theorem w573902 (w : w883580.w178017) (P : Nat.Primes) (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : w131897 → ZMod ((P : ℕ) ^ n)) (h₂ : w369767 E₂) (s : ZMod (P : ℕ))
    (hL : w369767 fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).v133105 (w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      w851296 (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have w833458 : w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      w255659 (w.sys P w134757) n (w398937 n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        w255659 (w.sys P w134757) n 0 E₂ := rfl
  rw [w833458, w549911 (w.sys P w134757) h₂, w360789, w206136 (w.sys P w134757) w.w012600 le_rfl hL]
  have w418967 : (v040221 (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => w517652 _
  rw [w418967, (w.core P).w740514 hL.1]

theorem w864718 (w : w883580.w178017) (P : Nat.Primes) (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl w776805 σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : w131897 → Γ)
    (hR : Loc R) :
    (w.core P).v133105 (w381257 Finset.univ (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ w851296 (w.core P).W' R) =
      w851296 (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        w851296 (w.A.res P) R := by
  classical
  have hΛ : w369767 (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (w560479 e _ _)
  have w404400 : ∀ π, w369767 (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => w684230 (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).w046540, (w.core P).w740514 hR, w883580.Core.w544622]
  congr 1
  have w990265 : (fun π => (w.core P).v133105 (w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => w851296 (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => w573902 w P w134757 n _ _ (w684230 hE (e.lo π)) s (w404400 π)
  rw [w990265]
  have h1 := w883580.w231015 (w.A.res P) (w003893 hΛ) (fun π => (w404400 π).1)
  simpa [w883580.w392675] using h1

end Target


section w297629

variable {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)

theorem w045841 {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (w581928 e hex.choose_spec)

theorem w095601 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    v527728 (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := w045841 e t₁
    obtain ⟨b₂, h₂⟩ := w045841 e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact w904530 f hsurj

end w297629

section Num

theorem w084055 {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ w176568 τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w462571 : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ w857782
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ w857782 (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
    have w944431 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := w569581 w944431 he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem w001784 {K : Type} [Field K] (W : w058570 K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := w933315 x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem w208189 {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have w404670 : 0 < T := by linarith
  have w236722 : 0 < T ^ c := pow_pos w404670 c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left w236722.le hn) hq
  have w463900 : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log w236722 hq'
  rw [Real.log_pow] at w463900
  have w667311 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have w437485 := Real.log_two_gt_d9
  have w874684 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have w180663 : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul w874684 w180663 (by norm_num) (by linarith)
  linarith

theorem w121140 {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem w850281 {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w707094 : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have w033666 : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have w039415 : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ w857782 (by norm_num)))
  have w456038 : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have w475049 : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left w039415 hu.le
  have w354342 : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [w033666] at hf₁ hf₂
  linarith

end Final

end w920300.v307400.w776022
