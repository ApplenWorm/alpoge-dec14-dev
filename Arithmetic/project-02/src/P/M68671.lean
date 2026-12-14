import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem w213314 : w173279 := by
  intro hC w315744 w775492 hK w962639 w886360 hSU w886503 k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb w795580 w617340 hSp
  have w898973 : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (w962639 k F X hg Q).1
  have w817848 : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ w684590 X.D i0 →
      Q.ι s ∈ w169090 Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs w573381
    have h1 := (hC.w335429 Q.Φ Q.G _ _).1 ((w962639 k F X hg Q).2.1 n s hs)
    have h2 := ((w886360 k F X hg Q Δ hΔ i0).1 s).1 w573381
    refine (hC.w335429 Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [w898973] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have w143568 : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((w315744 k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have w469238 : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine w866021 (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact w580702 (fun f hf => w143568 a' a u f hu hf) (fun f hf => w143568 b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have w926983 : ∀ s t, s ∈ w744042 X a' b' i' → t ∈ w744042 X a b i → s * t ∈ w744042 X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, w344415⟩ := Submodule.mem_inf.1 hs
    obtain ⟨w038255, w342257⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨w469238 s t hs1 w038255, ((w886360 k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.w058150 hC.w633397 (((w886360 k F X hg Q Δ hΔ i').1 s).1 w344415) (((w886360 k F X hg Q Δ hΔ i).1 t).1 w342257)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : v211053 Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : v211053 Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' w744042 X a' b' i') with hM
  have w091560 : M ≤ w169090 Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact w817848 b' i' s (w570544 le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have w559697 : ∀ P' : w877358 Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.v121985 s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := w617340 P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have w085560 : (B - A).v957260 = (b - b') * (2 * w236986 k F - 2) - i + i' := by
    rw [hA, hB, w670036, w763942, w763942, w706039, w706039, w354840, w354840, w221478, w221478,
      hC.w350606 Q.Φ Q.G Q.Y, Q.w858492]
    ring
  have w828658 := w775492 Q.Φ Q.G Q.Y A B M w091560 w559697 (by rw [w085560, Q.w858492]; exact w795580)
  have w974735 := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, w441559⟩ := Submodule.mem_inf.1 he
  apply w886503 k F X hg Q
  have h1 := w817848 (b + b') (i + i') e he1 w441559
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) w974735) (w828658 h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, w926983 s t hs ht, map_mul _ _ _⟩

end w439130.w902588.v878938
