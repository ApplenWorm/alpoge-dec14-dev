import P.M43977
import P.M51070
set_option autoImplicit false

namespace w803620.w400944
open IntermediateField Set w740347.w196953.J w955610 Submodule w803620.w013702.v155653
open w848704 (w687479)
section
variable {k R σ σ' : Type} [Field k] [Field R] [Algebra k R] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {p : ℕ} {u : σ → R} {C : R →+ R}
theorem w553629 (ε : σ' ≃ σ) {g : R} (h : ∃ h : (σ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, u i ^ (α i).1) :
    ∃ h : (σ' → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, (u ∘ ε) i ^ (α i).1 := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨fun α => h (α ∘ ε.symm), (Fintype.sum_equiv (ε.arrowCongr (Equiv.refl _)) _ _ fun α => ?_).symm⟩
  exact congrArg₂ _ rfl (Fintype.prod_equiv ε _ _ fun i => by simp)
omit [DecidableEq σ] [DecidableEq σ'] in
theorem w011656 (ε : σ' ≃ σ) (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (α : σ' → Fin p) :
    C (∏ i, (u ∘ ε) i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := by
  rw [Fintype.prod_equiv ε _ (fun i => u i ^ ((α ∘ ε.symm) i).1) fun i => by simp, mon]
  exact if_congr (ε.symm.forall_congr_right (q := fun i => (α i).1 + 1 = p)) rfl rfl
theorem mono (w022064 : ∀ c : k, ∃ d, d ^ p = c) (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (p0 : 0 < p) {u' : σ → R} (u0 : ∀ i, u i * u' i = 1)
    {T : Finset (σ →₀ ℕ)} (c : (σ →₀ ℕ) → k) {γ : σ →₀ ℕ} (hγ : γ ∈ T) (c1 : c γ = 1) (l : ∀ α ∈ T, ∀ i, α i < p) :
    C ((∏ i, u i) ^ p * (∑ α ∈ T, algebraMap k R (c α) * ∏ i, u i ^ α i) * ∏ i, u' i ^ (γ i + 1)) = 1 := by
  have e : ∀ α : σ →₀ ℕ, (∏ i, u i) ^ p * (algebraMap k R (c α) * ∏ i, u i ^ α i) * ∏ i, u' i ^ (γ i + 1) =
      algebraMap k R (c α) * ∏ i, u i ^ (α i + (p - (γ i + 1))) := fun α => by
    rw [mul_left_comm, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show γ i + 1 ≤ p from l γ hγ i)
    have h : u i ^ (γ i + 1) * u' i ^ (γ i + 1) = 1 := by rw [← mul_pow, u0, one_pow]
    rw [Nat.add_sub_cancel_left]
    linear_combination (u i ^ (α i + m)) * h
  have f : ∀ (d : k) (n : σ → ℕ), C (algebraMap k R (d ^ p) * ∏ i, u i ^ n i) =
      (algebraMap k R d * ∏ i, u i ^ (n i / p)) * if ∀ i, n i % p + 1 = p then 1 else 0 := fun d n => by
    rw [← mon fun i => ⟨n i % p, Nat.mod_lt _ p0⟩, ← lin, mul_pow, map_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp only [← pow_mul, ← pow_add, Nat.div_add_mod']
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single_of_mem γ hγ fun α hα n => ?_]
  · rw [e, c1, map_one, one_mul]
    exact (mon fun i => ⟨γ i + (p - (γ i + 1)), by have := l γ hγ i; omega⟩).trans (if_pos fun i => by have := l γ hγ i; dsimp only; omega)
  obtain ⟨d, hd⟩ := w022064 (c α)
  rw [e, ← hd, f, if_neg fun h => n (Finsupp.ext fun i => ?_), mul_zero]
  have h1 := h i
  have h2 := l γ hγ i
  have h3 := l α hα i
  rcases lt_or_ge (α i + (p - (γ i + 1))) p with a | a
  · rw [Nat.mod_eq_of_lt a] at h1; omega
  · rw [Nat.mod_eq_sub_mod a, Nat.mod_eq_of_lt (by omega)] at h1; omega
end

def v048702 (β σ : Type) : {j : Option β ⊕ σ // j ≠ .inl none} ≃ β ⊕ σ where
  toFun
    | ⟨.inl (some b), _⟩ => .inl b
    | ⟨.inl none, h⟩ => (h rfl).elim
    | ⟨.inr a, _⟩ => .inr a
  invFun := Sum.elim (fun b => ⟨.inl (some b), by simp⟩) fun a => ⟨.inr a, by simp⟩
  left_inv
    | ⟨.inl (some _), _⟩ => rfl
    | ⟨.inl none, h⟩ => (h rfl).elim
    | ⟨.inr _, _⟩ => rfl
  right_inv := by rintro (b | a) <;> rfl

def w450011 : Prop := ∀ (L S σ σ' : Type) [Field L] [Field S] [Algebra w687479 L] [Algebra w687479 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  (O : ValuationSubring L) (φ : O →+* S) (i : σ) (ε : {j // j ≠ i} ≃ σ') (u : σ → L) E (w : σ' → S) Δ, Function.Surjective φ → IsLocalHom φ →
  (∀ c : w687479, w583508 φ (algebraMap w687479 L c) (algebraMap w687479 S c)) → w387038 (k := w687479) u E → w220459 w687479 O u i → w369767 O (u i) → (∀ j, w583508 φ (u j.1) (w (ε j))) → w387038 (k := w687479) w Δ →
  ∀ (v : σ' → S) (P : MvPolynomial σ' w687479) A n r g η, w707046 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, w583508 φ g ((A * ∏ i, v i) ^ n) →
    w583508 φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * w707046 Δ v) → ∃ m, w583508 φ (u i * m) (A * w707046 Δ v) ∧
    ∀ U, w927134 w687479 U → ∀ a, ∀ β ≠ (0 : L), w588642 E U (n * a) g (U.valuation β ^ n) → w588642 E U (r * a + 1) η (U.valuation β ^ r) → w588642 E U (a + 1) m (U.valuation β)

theorem w757643 (w676138 : w803620.w846000) (w840570 : w803620.w931621) (rel : w803620.w243048) (log : w803620.w938007) (w254406 : w450011) : w803620.w600981 := by
  intro Ω L S β σ _ _ _ _ _ _ _ _ _ _ _ _ O φ t y D s y' Δ fg _ f w269440 un w592866 lo cs hs hy f' F ι _ _ _ x hF
  have := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
  have w628036 : ∀ U : ValuationSubring L, w927134 Ω U → w927134 w687479 U := fun U d => ⟨d.1, fun c => IsScalarTower.algebraMap_apply w687479 Ω L c ▸ d.2 _⟩
  obtain ⟨E, w864189⟩ := (w676138 w687479 L fg _ _ w269440.1).1.exists
  obtain ⟨r1, r2⟩ := rel w687479 Ω L _ σ _ E D .inr w864189 f (Sum.forall.2 ⟨fun j _ => ⟨_, rfl⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  have hw : ∀ j, w583508 φ (Sum.elim (algebraMap Ω L ∘ t) y j.1) (Sum.elim s y' (v048702 β σ j)) := (v048702 β σ).symm.forall_congr_right.1 (Sum.forall.2 ⟨hs, hy⟩)
  have w553964 := (log w687479 L fg _ _ E w864189 O _ _ E w269440 un ((Function.update_eq_self (.inl none) (Sum.elim (algebraMap Ω L ∘ t) y)).symm ▸ w864189)).2 S φ
    (Sum.elim s y' ∘ v048702 β σ) (Δ ∘ v048702 β σ) lo cs hw ⟨f'.fg, (isTranscendenceBasis_equiv _).2 f'.tb, fun a b =>
      (f'.dual _ _).trans (if_congr (v048702 β σ).injective.eq_iff rfl rfl)⟩
  refine ⟨fun w c => ⟨⟨⟨v163401 φ {g | w161820 D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}, ?_⟩, 0,
    fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩, ⟨⟨⟨1, fun U _ => ⟨0, fun _ => zero_mem U, by simp⟩, map_one φ⟩,
      fun i => ⟨x i, fun U _ => ⟨0, fun _ => zero_mem U, ?_⟩, rfl⟩⟩, fun w c w' c' => mul_le.2 ?_, fun w c g H => ?_, ?_⟩, fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((w840570 Ω L f.fg σ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', ⟨o, ho⟩, e⟩ := hF ⟨a, rfl⟩
    exact ⟨a' * b, fun U d => w396678 (q U d) (ho ▸ d.2 o), by rw [map_mul, e, Algebra.smul_def]⟩
  · rw [pow_zero, mul_one]
    exact (le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ i))).trans_eq (pow_one _).symm
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    refine ⟨a * b, fun U d => ?_, map_mul φ a b⟩
    have := ((w840570 Ω L f.fg σ y D f U d).2.2 _ _ _ (p U d)).2.1 _ _ _ (q U d)
    rwa [← pow_add] at this
  · choose a G e using H
    have w355409 : w583508 φ (v778588 (D ·) fun o => (a o).1) (v778588 (Δ <| .inr ·) g) := w583508.det (Option.forall.2 ⟨fun o => ⟨_, e o⟩, fun b o =>
      show w583508 φ (D b (a o).1) (Δ (.inr b) (g o)) from r1 b (a o).1 ▸ e o ▸ w553964 ((v048702 β σ).symm (.inr b)) (a o)⟩)
    refine ⟨⟨_, w355409.1⟩, fun U d => ?_, w355409.2⟩
    have := w443592 w840570 f d fun o => G o U d
    rwa [← pow_mul'] at this
  · rintro v P g n r w c w271445 n0 w057762 γ hγ ⟨a, p, w986238⟩ ⟨b, q, w779527⟩
    obtain ⟨m, hm, am⟩ := w254406 L S _ _ O φ _ (v048702 β σ) _ E _ Δ w592866 lo cs w864189 w269440 un hw f' v P g n r a (algebraMap Ω L (t none)⁻¹ * b) w271445 n0 w057762 γ hγ ⟨_, w986238⟩
      (show w583508 φ (algebraMap Ω L (t none) * _) _ by rw [map_inv₀, mul_inv_cancel_left₀ un.1]; exact ⟨_, w779527⟩)
    refine ⟨⟨_, hm.1⟩, fun U d => ?_, hm.2⟩
    obtain ⟨δ, hδ⟩ := U.valuation_surjective (ht (fun i => (x i : L)) U ^ c)
    have A := am U (w628036 U d) w δ ((Valuation.ne_zero_iff _).1 (hδ.trans_ne (pow_ne_zero c (one_pos.trans_le (le_max_left _ _)).ne')))
    rw [r2 U d, r2 U d, r2 U d, hδ, ← pow_mul', ← pow_mul'] at A
    exact w396678 (A (p U d) (w396678 (q U d) (d.2 _))) (d.2 (t none))
end w803620.w400944
