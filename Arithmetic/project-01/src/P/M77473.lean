import P.M51818

open Matrix

namespace w675311.K.v999912
variable {ι σ : Type} [Fintype ι] [Fintype σ] (L : (σ → ℚ) →ₗ[ℚ] ι → ℚ)

theorem proj (V : Submodule ℚ (ι → ℚ)) (β : ι → ℚ) : ∃ v ∈ V, ∀ u ∈ V, u ⬝ᵥ (β - v) = 0 := by
  have c : IsCompl V (LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ) V) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => (dotProduct_comm y x).trans h).2
      (Submodule.disjoint_def.2 fun x a b => dotProduct_self_eq_zero.1 (b x a))
  obtain ⟨v, w573381, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top : β ∈ _)
  exact ⟨v, w573381, fun u hu => by rw [add_sub_cancel_left]; exact hz u hu⟩

def w103285 (c : σ → ℚ) : Prop := (∀ s, 0 ≤ c s) ∧ ∑ s, c s = 1 ∧
  ∀ d : σ → ℚ, ∑ s, d s = 1 → (∀ s, c s = 0 → d s = 0) → L d ⬝ᵥ L c = L c ⬝ᵥ L c

theorem w300929 (v : ι → ℚ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem v478784 (n : ℕ) : ∀ c : σ → ℚ, (Finset.univ.filter fun s => c s ≠ 0).card = n → (∀ s, 0 ≤ c s) → ∑ s, c s = 1 →
    ∃ c', w103285 L c' ∧ L c' ⬝ᵥ L c' ≤ L c ⬝ᵥ L c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn c0 c1
    let A : Submodule ℚ (σ → ℚ) :=
      { carrier := {a | ∑ s, a s = 0 ∧ ∀ s, c s = 0 → a s = 0}
        zero_mem' := ⟨by simp, fun _ _ => rfl⟩
        add_mem' := fun a b => ⟨by simp [Finset.sum_add_distrib, a.1, b.1], fun s h => by simp [a.2 s h, b.2 s h]⟩
        smul_mem' := fun r _ a => ⟨by simp [← Finset.mul_sum, a.1], fun s h => by simp [a.2 s h]⟩ }
    obtain ⟨_, ⟨a, ha, rfl⟩, o⟩ := proj (A.map L) (L c)
    have line : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → L (c - t • a) ⬝ᵥ L (c - t • a) ≤ L c ⬝ᵥ L c := fun t t0 t1 => by
      have h1 := o _ ⟨a, ha, rfl⟩
      have h2 := w300929 (L a)
      simp only [map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (L c) (L a)] at h1 ⊢
      rw [sub_eq_zero.1 h1]
      nlinarith [mul_nonneg t0 h2, mul_nonneg (mul_nonneg t0 h2) (sub_nonneg.2 t1)]
    have w942729 : ∀ t : ℚ, ∑ s, (c - t • a) s = 1 := fun t => by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, c1, ha.1]
    by_cases q : ∀ s, a s ≤ c s
    · refine ⟨c - (1 : ℚ) • a, ⟨fun s => by simpa using q s, w942729 1, fun d d1 w398810 => ?_⟩, line 1 zero_le_one le_rfl⟩
      have : d - (c - (1 : ℚ) • a) ∈ A := ⟨(Finset.sum_sub_distrib d (c - (1 : ℚ) • a)).trans (by rw [d1, w942729 1, sub_self]),
        fun s h => by
          have e : (c - (1 : ℚ) • a) s = 0 := by simp [h, ha.2 s h]
          rw [Pi.sub_apply, w398810 s e, e, sub_zero]⟩
      have := o _ ⟨_, this, rfl⟩
      rw [one_smul] at this ⊢
      rwa [map_sub L d, ← map_sub L c, sub_dotProduct, sub_eq_zero] at this
    · push Not at q
      obtain ⟨r, hr⟩ := q
      have w575353 : 0 < a r := (c0 r).trans_lt hr
      obtain ⟨m, hm, w544947⟩ := (Finset.univ.filter fun s => 0 < a s).exists_min_image (fun s => c s / a s) ⟨r, by simpa using w575353⟩
      have m0 : 0 < a m := by simpa using hm
      have t0 : 0 ≤ c m / a m := div_nonneg (c0 m) m0.le
      refine (ih _ ((Finset.card_lt_card ?_).trans_eq hn) (c - (c m / a m) • a) rfl (fun s => ?_) (w942729 _)).imp fun c' k =>
        ⟨k.1, k.2.trans (line _ t0 ((w544947 r (by simpa using w575353)).trans ((div_le_one w575353).2 hr.le)))⟩
      · refine (Finset.ssubset_iff_of_subset fun s => ?_).2 ⟨m, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h z => h (by simp [z, ha.2 s z])
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun z => m0.ne' (ha.2 m z)
        · simp [m0.ne']
      · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
        by_cases p : 0 < a s
        · exact (le_div_iff₀ p).1 (w544947 s (by simpa using p))
        · exact (mul_nonpos_of_nonneg_of_nonpos t0 (not_lt.1 p)).trans (c0 s)

theorem v540313 [Nonempty σ] : ∃ c : σ → ℚ, (∀ s, 0 ≤ c s) ∧ ∑ s, c s = 1 ∧
    ∀ d : σ → ℚ, (∀ s, 0 ≤ d s) → ∑ s, d s = 1 → L c ⬝ᵥ L c ≤ L d ⬝ᵥ L d := by
  classical
  have fin : ((fun c => L c ⬝ᵥ L c) '' {c | w103285 L c}).Finite := by
    refine (Set.finite_iUnion (f := fun S : Set σ => {x | ∃ c, w103285 L c ∧ {s | c s = 0} = S ∧ L c ⬝ᵥ L c = x})
      fun S => Set.Subsingleton.finite ?_).subset ?_
    · rintro _ ⟨c, k, e, rfl⟩ _ ⟨c', k', e', rfl⟩
      rw [← k.2.2 c' k'.2.1 fun s h => (e.trans e'.symm).le h, ← k'.2.2 c k.2.1 fun s h => (e.trans e'.symm).ge h, dotProduct_comm]
    · rintro _ ⟨c, k, rfl⟩
      exact Set.mem_iUnion.2 ⟨_, c, k, rfl, rfl⟩
  obtain ⟨c₀, k₀, -⟩ := v478784 L _ (Pi.single (Classical.arbitrary σ) 1) rfl (fun s => by rw [Pi.single_apply]; positivity) (by simp)
  obtain ⟨_, ⟨c, k, rfl⟩, w544947⟩ := Set.exists_min_image _ id fin ⟨_, c₀, k₀, rfl⟩
  refine ⟨c, k.1, k.2.1, fun d d0 d1 => ?_⟩
  obtain ⟨d', k', le⟩ := v478784 L _ d rfl d0 d1
  exact (w544947 _ ⟨d', k', rfl⟩).trans le
end w675311.K.v999912

namespace w675311.K
open v999912

theorem w989435 : w622363 := by
  intro ι σ _ _ _ w
  classical
  obtain ⟨c, c0, c1, w544947⟩ := v540313 (Fintype.linearCombination ℚ w)
  refine ⟨c, c0, c1, fun t => ?_⟩
  have key : ∀ ε : ℚ, 0 ≤ ε → ε ≤ 1 → (∑ s, c s • w s) ⬝ᵥ (∑ s, c s • w s) ≤
      ((∑ s, c s • w s) + ε • (w t - ∑ s, c s • w s)) ⬝ᵥ ((∑ s, c s • w s) + ε • (w t - ∑ s, c s • w s)) := fun ε e0 e1 => by
    have := w544947 (c + ε • (Pi.single t 1 - c)) (fun s => by
      have : (0 : ℚ) ≤ (Pi.single t 1 : σ → ℚ) s := by rw [Pi.single_apply]; positivity
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [mul_nonneg e0 this, mul_nonneg (sub_nonneg.2 e1) (c0 s)])
      (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, c1])
    rwa [map_add, map_smul, map_sub, Fintype.linearCombination_apply_single, one_smul, Fintype.linearCombination_apply] at this
  generalize ∑ s, c s • w s = β at key ⊢
  rw [← sub_nonneg, ← dotProduct_sub]
  generalize w t - β = u at key ⊢
  by_contra! h
  have h2 := w300929 u
  have p : 0 < u ⬝ᵥ u - β ⬝ᵥ u := by linarith
  have e0 : 0 < -(β ⬝ᵥ u) / (u ⬝ᵥ u - β ⬝ᵥ u) := div_pos (by linarith) p
  have := key _ e0.le ((div_le_one p).2 (by linarith))
  have e : -(β ⬝ᵥ u) / (u ⬝ᵥ u - β ⬝ᵥ u) * (u ⬝ᵥ u - β ⬝ᵥ u) = -(β ⬝ᵥ u) := div_mul_cancel₀ _ p.ne'
  generalize -(β ⬝ᵥ u) / (u ⬝ᵥ u - β ⬝ᵥ u) = ε at e0 this e
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm u β] at this
  have h3 : 0 ≤ 2 * (β ⬝ᵥ u) + ε * (u ⬝ᵥ u) := le_of_mul_le_mul_left (by linarith) e0
  nlinarith [mul_pos e0 (neg_pos.2 h)]
end w675311.K
