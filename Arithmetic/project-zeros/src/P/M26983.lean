module

public import P.M58629
public import P.M51577
public import P.M58155
public import P.M24116
public import P.M11065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w350218

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v477383

private theorem w940423 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem w891172 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B := by
  unfold v780494
  exact measureReal_union_le _ _

private theorem w906807 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : w131897 → ∀ α, ZMod (q α)} (w512847 : w369767 Z) (α : τ) : w369767 fun o => Z o α := by
  have hb : v527728 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    w904530 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact w512847.comp hb

private theorem w857180 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : w932335.v780494 P ≤ (s.card : ℝ) / n := by
  classical
  unfold w932335.v780494
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem w634441 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    w001460 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have w646646 : 0 < M := by linarith
  unfold w001460
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul w646646.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have w694113 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one w646646]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have w033666 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [w033666]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem w276707 {σ : Type} [Fintype σ] [DecidableEq σ] {Pl w776805 : Type} (e : w561867 Pl w776805 σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : w131897 → Box Q} (hB : w369767 B) :
    v780494 (fun o => ((e.w381272 u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have w388665 : w369767 fun o => B o (e.up π) := w906807 hB _
  have w396826 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have w137697 : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ w396826]
    have := mul_le_mul_of_nonneg_right w137697 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.w381272 (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z w512847
      rw [not_le] at w512847
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have w978027 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.w449472]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ v780494 (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          w940423 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = w932335.v780494 (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          w063112.w134808 w388665 (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          w857180 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.w381272 u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z w512847
      rw [not_lt] at w512847
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have w978027 : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have w415551 : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.w449472]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast w978027.trans w512847
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast w415551
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have w952903 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ v780494 (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          w940423 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = w932335.v780494 (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          w063112.w134808 w388665 (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          w857180 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, w952903]
      _ ≤ K⁻¹ := hfin

theorem w126198 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : w131897 → ∀ α, ZMod (q α)} (w512847 : w369767 Z) (α : τ) : w369767 fun o => Z o α :=
  w906807 w512847 α

variable {Pl w776805 σ : Type}

theorem w399366 [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : w131897 → Box Q} (hB : w369767 B) (α : σ) : w369767 fun o => e.w381272 u (B o) α :=
  w906807 (v477383.w723595 (e.w259327 u) B hB) α

theorem w807383 (e : w561867 Pl w776805 σ) (π : Pl) : ¬ e.w907039 (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem w591941 (e : w561867 Pl w776805 σ) (j : w776805) : ¬ e.w907039 (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem w831987 {m : ℕ} [NeZero m] (e : w561867 Pl w776805 σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.w381272 (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.w449472]
  push_cast
  simp

theorem w728491 [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : w561867 Pl w776805 σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : w131897 → Box Q} (hB : w369767 B) {E : σ → w131897 → ZMod m}
    (hE : w098394 τ E (fun α => w136914 fun o => B o α)) :
    w369767 (fun o α => e.w381272 (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, v780494 (fun o => e.w381272 (q := fun _ => m) u (fun β => E β o) α ≠
        w398963 m (w136914 fun o => e.w381272 u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨v477383.w723595 (e.w259327 (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases w974735 : e.w907039 α
  · obtain ⟨π, rfl⟩ := w974735
    calc _ ≤ v780494 (fun o => (E (e.up π) o ≠ w398963 m (w136914 fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ w398963 m (w136914 fun o => B o (e.lo π)) o) ∨
              ((e.w381272 u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine w940423 fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [w831987]
          simp only [w398963, w136914] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (w891172 _ _).trans (add_le_add ((w891172 _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (w276707 e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.w381272 (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.w034583 u _ α w974735
    have h2 : (fun o => e.w381272 u (B o) α) = fun o => B o α :=
      funext fun o => e.w034583 u _ α w974735
    simp only [h1, h2]
    linarith [hE.2 α]

theorem w377017 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {𝒦 : Set W.M.F}

theorem w562505 (h : w062227 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    w381257 Finset.univ g = w381257 Finset.univ (fun a => g (Sum.inl a)) ⊞₂ w381257 Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, w883580.Cone.w231364.w213974 h hd (fun x _ => hg x),
    w368836.w200271 h _ (fun x _ => hg _), w368836.w200271 h _ (fun x _ => hg _)]
  rfl

theorem w585831 (h : w062227 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    w381257 Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, w883580.Cone.w231364.w232322 h (by decide) (fun i _ => hu i)]
  congr 1
  unfold w381257
  simp

theorem w739272 (h : w062227 𝒦) {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    (e : w561867 Pl w776805 σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    w381257 Finset.univ f =
      w381257 Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : w381257 Finset.univ f = w381257 Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, w368836.w200271 h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, w562505 h _ (fun x => hf _), w562505 h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, w883580.Cone.w231364.w886462 h _ _ (fun q => hf _)]
  refine w368836.w660159 fun π _ => ?_
  rw [w585831 h _ (fun i => hf _)]
  rfl

end Flat

end w920300.v307400.w350218
