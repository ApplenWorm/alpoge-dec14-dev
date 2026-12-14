import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w132780 : w937280 := by
  intro w265480 w357546 de w110838 ga L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have fin : Module.Finite Ω (C.X.R n 0) := w265480.w482450.w581873 _ _ _
  have mv := fun γ : Ω ≃ₐ[C.N.1] Ω => w357546 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.w144029 γ⟩ (C.fix γ)
  obtain ⟨r, e, he, li, inv, rat⟩ := de L Ω F t ht hg C _ fin fun γ => (mv γ).2.1 n
  have w528699 : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.w144029, Algebra.smul_def]
  obtain ⟨g, c, w684781, hon⟩ := (w265480.w246212.degree L Ω t ht F F F).w691511 C.N (C.ν n) r e b li (fun γ b b' h a => by
    rw [v861911.ν, (mv γ).2.2 n b.1 b'.1 h]
    simp [w528699, inv, v861911.ν]) (he ▸ (w110838 L Ω F t ht hg C b n hn).1)
  have w891789 := fun γ i => (rat (g i)).2 (w684781 i) γ
  have pm : ∀ i, ∑ j, g i j • e j ∈ C.X.R n 0 := fun i =>
    he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have fx : ∀ i : Fin r, ∀ a : Ω, (∀ γ : Ω ≃ₐ[C.N.1] Ω, γ a = a) → a ∈ C.N.1 := fun i a h =>
    (rat fun _ => a).1 (fun γ => by simp [w528699, inv, h]) i
  generalize hp : (fun i => ∑ j, g i j • e j) = p at *
  replace hp := fun i => congrFun hp i
  simp only [hp] at hon w891789 pm
  have w095620 : C.ν n b 0 = 0 := by simpa using (hon 0).trans_le (Finset.sup_le fun _ _ => (map_zero b.1).le)
  have c0 : ∀ j, c j ≠ 0 := fun j h => by simpa [h, w095620] using (w927731 hon).1 j
  obtain ⟨u0, ⟨w, w502155, hw⟩, w739387⟩ := (w265480.w246212.mean L Ω t ht).w405995 C.N b
  have w579066 : w ≠ 0 := fun h => by simp [← hw, h, w553964] at u0
  have ex : ∀ j, ∃ a ∈ C.N.1, a ≠ 0 ∧ b.1 a ≤ b.1 (c j) ∧ ∀ x ∈ C.N.1, b.1 x ≤ b.1 (c j) → b.1 x ≤ b.1 a := fun j => by
    have a0 := zpow_ne_zero ⌈w553964 (b.1 (c j)) / b.v791575 C.N⌉ w579066
    refine ⟨_, zpow_mem w502155 _, a0, ?_, fun x hx h => (eq_or_ne x 0).elim (fun h => by simp [h]) fun x0 => ?_⟩
    · rw [← w240364 ((map_ne_zero _).2 (c0 j)) ((map_ne_zero _).2 a0), map_zpow₀, w129929, hw, ← div_le_iff₀ u0]
      exact Int.le_ceil _
    · obtain ⟨m, hm⟩ := w739387 x hx
      rw [← w240364 ((map_ne_zero _).2 (c0 j)) ((map_ne_zero _).2 x0), hm, ← div_le_iff₀ u0, ← Int.ceil_le] at h
      rw [← w240364 ((map_ne_zero _).2 a0) ((map_ne_zero _).2 x0), map_zpow₀, w129929, hw, hm]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.2 h) u0.le
  choose a w466947 a0 a1 a2 using ex
  have cp : ∀ j, 0 < b.1 (c j) := fun j => pos_iff_ne_zero.2 ((map_ne_zero _).2 (c0 j))
  have nu : ∀ (x : Fin r → Ω) s, C.ν n b (∑ j, x j • a j • p j) ≤ s ↔ ∀ j, b.1 (x j * a j) ≤ s * b.1 (c j) := by
    intro x s
    have := hon fun j => x j * a j / c j
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _)] at this ⊢
    simp only [this, Finset.sup_le_iff, map_div₀, div_le_iff₀ (cp _), Finset.mem_univ, true_imp_iff]
  have w341340 : LinearIndependent Ω fun j => a j • p j := Fintype.linearIndependent_iff.2 fun x hx j => by
    simpa [a0] using (nu x 0).1 (by rw [hx, w095620]) j
  have sp : Submodule.span Ω (Set.range fun j => a j • p j) = C.X.R n 0 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact Submodule.smul_mem _ _ (pm j)))
      (by rw [← he, finrank_span_eq_card li, finrank_span_eq_card w341340])
  have inv' : ∀ γ j, C.ρ γ (a j • p j) = a j • p j := fun γ j => by
    rw [w528699, w891789, show γ (a j) = a j from γ.commutes ⟨_, w466947 j⟩]
  have w389279 : ∀ j, C.ν n b (a j • p j) ≤ 1 := fun j => by
    simpa [Pi.single_apply] using (nu (Pi.single j 1) 1).2 fun l => by
      rw [Pi.single_apply]
      split_ifs <;> simp [a1]
  have w617307 : ∀ x : Fin r → Ω, (∀ γ, C.ρ γ (∑ j, x j • a j • p j) = ∑ j, x j • a j • p j) → ∀ j, x j ∈ C.N.1 :=
    fun x h j => fx j _ fun γ => Fintype.linearIndependent_iffₛ.1 w341340 (fun j => γ (x j)) x (by
      simpa only [map_sum, w528699 γ (x _), inv'] using h γ) j
  refine ⟨r, _, sp, inv', w389279, ga Ω F b.1 _ r _ w341340 (fun j => ⟨Submodule.smul_mem _ _ (pm j), fun γ => inv' γ j, w389279 j⟩)
    fun q hq => ?_, w617307⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (sp.ge hq.1)
  refine ⟨x, fun j => ?_, rfl⟩
  have := a2 j _ (mul_mem (w617307 x hq.2.1 j) (w466947 j)) (by simpa using (nu x 1).1 hq.2.2 j)
  rwa [map_mul, mul_le_iff_le_one_left (pos_iff_ne_zero.2 ((map_ne_zero _).2 (a0 j)))] at this

end w439130.w902588.w880667
