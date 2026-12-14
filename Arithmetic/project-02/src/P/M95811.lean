import P.M11656

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

theorem w610098 : w513198 := by
  intro _ F M _ _ _ v w573381 hr d f hf
  classical
  suffices h : ∀ e ≤ d, ∃ g : Fin e → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i => v (g i) from h d le_rfl
  intro e
  induction e with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ e ih =>
    intro he
    obtain ⟨g, hg, w586492, hi⟩ := ih (by omega)
    by_cases h : ∃ u ∈ Submodule.span F (range f), u ≠ 0 ∧ v u ∉ range fun i => v (g i)
    · obtain ⟨u, hu, u0, hn⟩ := h
      refine ⟨Fin.cons u g, Fin.cases hu hg, Fin.cases u0 w586492, ?_⟩
      convert Fin.cons_injective_of_injective hn hi using 1
      exact funext (Fin.cases rfl fun _ => rfl)
    push Not at h
    have key : ∀ u ∈ Submodule.span F (range f), u ∉ Submodule.span F (range g) → ∃ i ∈ Finset.univ.filter fun i =>
        ∃ u ∈ Submodule.span F (range f), u ∉ Submodule.span F (range g) ∧ v (g i) = v u, v (g i) = v u :=
      fun u hu hn => by
        obtain ⟨i, hi⟩ := h u hu fun e => hn (e ▸ zero_mem _)
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, u, hu, hn, hi⟩, hi⟩
    have hlt : ¬Submodule.span F (range f) ≤ Submodule.span F (range g) := fun hle => by
      have := FiniteDimensional.span_of_finite F (finite_range g)
      have h1 := (Submodule.finrank_mono hle).trans (finrank_range_le_card g)
      rw [finrank_span_eq_card hf, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨u₀, h₀, h₀'⟩ := SetLike.not_le_iff_exists.1 hlt
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ (fun i => v (g i)) ((key u₀ h₀ h₀').imp fun _ h => h.1)
    obtain ⟨-, u, hu, hn, e1⟩ := Finset.mem_filter.1 hi
    have w961853 : v (g i) ≠ 0 := (map_ne_zero v).2 (w586492 i)
    obtain ⟨c, hc⟩ := hr (u / g i) (by rw [map_div₀, ← e1, div_self w961853])
    obtain ⟨j, hj, e2⟩ := key (u - c • g i) (sub_mem hu (Submodule.smul_mem _ c (hg i))) fun h' => hn (by
      simpa using add_mem h' (Submodule.smul_mem _ c (Submodule.subset_span (mem_range_self i))))
    refine absurd (hm j hj) (not_le.2 ?_)
    rw [e2, show u - c • g i = (u / g i - algebraMap F M c) * g i by
      rw [sub_mul, div_mul_cancel₀ _ (w586492 i), Algebra.smul_def], map_mul]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 w961853) hc

theorem w553079 : w364090 := by
  intro hD hP hS hW hF hV F M _ _ _ _ m x hx
  classical
  obtain ⟨q, q0, hq⟩ := hW m
  obtain ⟨v, w573381, hvx⟩ := hP F M _ x q hx.free q0
  obtain ⟨hr, he⟩ := hF F M m x v ⟨hx.v784864⟩ w573381 hx.free.ne_zero (by simpa only [hvx] using hq)
  simp only [hvx] at he
  have hX : ∀ s : Finset (Fin m), ∃ X : Finset M, s.image x ⊆ X ∧ ∑ i ∈ s, v510590 id {x i} ≤ v510590 id X := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp, w259036 _ _⟩
    | insert i s hi ih =>
      obtain ⟨X, h1, h2⟩ := ih
      obtain ⟨S, h3, h4, h5⟩ := hS M {x i} X
      refine ⟨S, ?_, by rw [Finset.sum_insert hi, h5]; gcongr⟩
      rw [Finset.image_insert]
      exact Finset.insert_subset (h3 (by simp)) (h1.trans h4)
  obtain ⟨X, h1, h2⟩ := hX .univ
  refine ⟨X, hx.w641148.mono h1, fun φ d ⟨f, hf, hl⟩ p₀ => ?_⟩
  obtain ⟨g, hg, w586492, hi⟩ := hV F M v w573381 hr d f hl
  choose e β e0 hβ using fun l => he (g l) (w586492 l)
  obtain ⟨n, n0, hn⟩ : ∃ n : ℕ, 0 < n ∧ ∀ l, ∃ γ : Fin m → ℤ, v (g l) ^ n = ∏ i, q i ^ γ i := by
    refine ⟨∏ l, e l, Finset.prod_pos fun l _ => e0 l, fun l => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem e (Finset.mem_univ l)
    exact ⟨fun i => β l i * k, by simp only [hk, pow_mul, hβ, ← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  choose γ hγ using hn
  refine ⟨n * p₀ + 1, by nlinarith, v753664.v868780 (ι := Fin d × (Fin m → Fin (n * p₀ + 1)))
    (fun a => g a.1 ^ (n * p₀ + 1) * ∏ i, x i ^ (a.2 i : ℕ)) (fun a => ?_) ((hD F M v w573381).1 _ _ (fun a =>
      mul_ne_zero (pow_ne_zero _ (w586492 _)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx.free.ne_zero i)))
      ?_) (by simp)⟩
  · rw [nsmul_add]
    refine w950745.mul (w950745.pow (w950745.v814383 (range_subset_iff.2 hf) (hg _)) _) (w950745.mono ?_
      (w950745.v227210 _ fun i _ => w950745.pow (w950745.v510590 id (Finset.mem_singleton_self (x i))) _))
    refine le_trans ?_ (nsmul_le_nsmul_right h2 _)
    rw [← Finset.sum_nsmul]
    exact Finset.sum_le_sum fun i _ => nsmul_le_nsmul_left (w259036 _ _) (a.2 i).2.le
  rintro ⟨l, α⟩ ⟨l', α'⟩ h
  simp only [map_mul, map_pow, map_prod, hvx] at h
  have hp : ∀ (l : Fin d) (α : Fin m → Fin (n * p₀ + 1)), (v (g l) ^ (n * p₀ + 1) * ∏ i, q i ^ (α i : ℕ)) ^ n =
      ∏ i, q i ^ (γ l i * (n * p₀ + 1 : ℕ) + (α i : ℕ) * n) := fun l α => by
    simp only [fun i => zpow_add₀ (q0 i), zpow_mul, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_pow, ← hγ,
      mul_pow]
    rw [pow_right_comm]
  have h3 := hq (fun i => γ l i * (n * p₀ + 1 : ℕ) + (α i : ℕ) * n - (γ l' i * (n * p₀ + 1 : ℕ) + (α' i : ℕ) * n)) (by
    simp only [fun i => zpow_sub₀ (q0 i), Finset.prod_div_distrib]
    rw [← hp l, h, hp]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (q0 i)))
  have h4 : α = α' := funext fun i => Fin.ext (by
    have h5 := congrFun h3 i
    have w911673 : ((n * p₀ + 1 : ℕ) : ℤ) ∣ (α i : ℕ) - (α' i : ℕ) :=
      ⟨(α i : ℕ) - (α' i : ℕ) + p₀ * (γ l i - γ l' i), by
        simp only [Pi.zero_apply] at h5
        push_cast at h5 ⊢
        linear_combination (-p₀) * h5⟩
    have := Int.eq_zero_of_abs_lt_dvd w911673 (abs_lt.2 (by have := (α i).2; have := (α' i).2; omega))
    omega)
  subst h4
  rw [mul_left_inj' (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (q0 i)),
    pow_left_inj₀ zero_le zero_le (by omega)] at h
  rw [hi h]

end w439130.w034418.v610620
