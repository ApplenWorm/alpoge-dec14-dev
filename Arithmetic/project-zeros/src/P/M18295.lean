module

public import P.M41945

@[expose] public section

noncomputable section

namespace w920300.w403676.w842836

open w357961 w357961.v746865 Matrix
open scoped ENNReal

variable {A : v746865} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem w302914 (v : J) :
    w996693 ℤ (fun i : ι => (i, v)) * (w996693 ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [w996693, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [w996693, Matrix.transpose_apply, hb]
  · simp

theorem w654727 (c : ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (c • t) = (c : ℚ) • w837720 ℚ t := by
  ext i j
  simp [w837720, Matrix.map_apply, Matrix.smul_apply]

theorem w492298 {μ : Type} (f : μ → ι) : w837720 ℚ (w996693 ℤ f) = w996693 ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [w837720, w996693, h]

theorem w947915 {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t := by
  ext i j
  simp [w837720, Matrix.mul_apply]

theorem w930890 (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (v747052.Sub.v361912 T).map (w837720 ℚ (c • w996693 ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [w654727, w492298, v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w744018, w491894]
  exact (T v).1.smul_mem _ (v747052.Sub.v089462.1 hx v)

theorem w288513 (v : J) (T : J → A.M.Sub ι) :
    (T v).map (w837720 ℚ (w996693 ℤ (fun i : ι => (i, v)))ᵀ) ≤ v747052.Sub.v361912 T := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  refine v747052.Sub.v089462.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [w830422, Finset.sum_eq_single i]
    · simp [w837720, w996693, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [w837720, w996693, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => v089970 A.M.W (w837720 ℚ (w996693 ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [w830422]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [w837720, w996693, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem w317596 (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • w996693 ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (v747052.Sub.v361912 T).map (w837720 ℚ P) ⊓ (T' v).v663963 (w837720 ℚ Q) ≤ (v747052.Sub.v361912 T').map (w837720 ℚ P) := by
  rw [v747052.Sub.v186788]
  intro y hy
  rw [v747052.Sub.v105341, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy1
  refine v747052.Sub.v501117.2 ⟨x, ?_, rfl⟩
  have h2 := v747052.Sub.v205885.1 hy2
  rw [← w963817, ← w947915, hQ, w654727, w492298, w744018, w491894] at h2
  have w173639 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ w173639, one_smul] at h4
  refine v747052.Sub.v089462.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact v747052.Sub.v089462.1 hx j

theorem w995467 {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem w283600 {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem w473026 (T : v556251) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := w924590.w800780 _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.w961613] at h1

theorem w895721 (T : v556251) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := w924590.w668624 _ _ _ _
    _ = T.rel U V := by rw [T.w644840 h, add_zero]

theorem w801113 (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • w996693 ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.w546686 ℓ P (v747052.Sub.v361912 T) ≤ A.w546686 ℓ P (v747052.Sub.v361912 T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (w322504.w553964 (T v) - w322504.w553964 (T' v))) := by
  classical
  have w414016 : v747052.Sub.v361912 T' ≤ v747052.Sub.v361912 T := v747052.Sub.v571246 fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set w268332 := (A.pl ℓ).T with w236722
  set X := A.w199037 ℓ ((v747052.Sub.v361912 T).map (w837720 ℚ P)) with hX
  set X' := A.w199037 ℓ ((v747052.Sub.v361912 T').map (w837720 ℚ P)) with hX'
  set w971503 := (A.w199037 ℓ (v747052.Sub.v361912 T)).map P with hB1
  set w564293 := (A.w199037 ℓ (v747052.Sub.v361912 T')).map P with w820070
  set C := A.w199037 ℓ (T' v) with hC
  set w934137 := A.w199037 ℓ (T v) with w933533
  set D := w971503.map Q ⊔ C with hD
  have w126173 : w971503 ≤ X := A.w536965 ℓ P _
  have w120726 : w564293 ≤ w971503 := v747052.Sub.v146988 P ((A.w199037 ℓ).monotone w414016)
  have h2 : w268332.rel (w971503 ⊔ X') w971503 ≤ w268332.rel X' w564293 := by
    have e1 : w268332.rel (w971503 ⊔ X') w971503 = w268332.rel X' w971503 := by
      have h := w268332.rel_map (1 : Matrix κ κ ℤ) X' w971503
      rw [v747052.Sub.v117787, v747052.Sub.w814341] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact w895721 w268332 w120726
  have w036682 : X ⊓ D.v663963 Q ≤ w971503 ⊔ X' := by
    rw [v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v105341] at hx
    obtain ⟨w912682, hxD⟩ := hx
    have w648890 := v747052.Sub.v205885.1 hxD
    rw [hD, v747052.Sub.v836936] at w648890
    obtain ⟨y, hy, z, hz, hyz⟩ := (w995467 _).1 w648890
    obtain ⟨b, hb, rfl⟩ := v747052.Sub.v501117.1 hy
    have hxb : x - b ∈ (X ⊓ C.v663963 Q).1 := by
      rw [v747052.Sub.v105341]
      refine ⟨w283600 _ w912682 (v747052.Sub.v186788.1 w126173 hb), ?_⟩
      refine v747052.Sub.v205885.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.v663963 Q ≤ X' := by
      rw [hX, hC, ← A.w373948 ℓ Q]
      exact (A.w199037 ℓ).monotone (w317596 P Q hc v hQ T T' hoff)
    rw [v747052.Sub.v836936]
    exact (w995467 _).2 ⟨b, hb, x - b, v747052.Sub.v186788.1 hXC hxb, by abel⟩
  have w449969 : C ≤ w934137 := (A.w199037 ℓ).monotone hle
  have w056727 : X.map Q ≤ w934137 := by
    refine (A.w536965 ℓ Q _).trans ?_
    rw [v747052.Sub.v708928, ← w947915, hQ]
    exact (A.w199037 ℓ).monotone (w930890 c v T)
  have w066420 : w971503.map Q ≤ w934137 := by
    rw [hB1, v747052.Sub.v708928, hQ]
    exact (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone (w930890 c v T))
  have w842349 : w934137 ∈ w268332.C ι := (A.w087250 ℓ (T v)).1.1
  have w491196 : C ∈ w268332.C ι := (A.w087250 ℓ (T' v)).1.1
  have hE : w268332.w857491 (padicValInt ℓ c) w934137 ≤ w971503.map Q := by
    rw [← A.w282760 ℓ w934137 w842349 c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (w996693 ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, w302914]
    rw [hm, ← v747052.Sub.v708928, ← v747052.Sub.v708928]
    refine v747052.Sub.v146988 Q (v747052.Sub.v146988 P ?_)
    exact (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone (w288513 v T))
  have h3 : w268332.rel X (w971503 ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (w322504.w553964 (T v) - w322504.w553964 (T' v))) := by
    calc w268332.rel X (w971503 ⊔ X') ≤ w268332.rel X (X ⊓ D.v663963 Q) := w895721 w268332 w036682
      _ = w268332.rel X (D.v663963 Q) := w268332.w961613 X _
      _ = w268332.rel (X.map Q ⊔ D) D := (w268332.rel_map Q X D).symm
      _ ≤ w268332.rel w934137 D := w473026 w268332 (sup_le w056727 (sup_le w066420 w449969))
      _ ≤ w268332.rel w934137 (C ⊔ w268332.w857491 (padicValInt ℓ c) w934137) :=
          w895721 w268332 (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * w268332.rel w934137 (C ⊔ w268332.w857491 1 w934137) := w920300.w403676.w264220 w268332 w491196 w842349 w449969 _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (w268332.v857391 w934137 - w268332.v857391 C) := by
          rw [w920300.w403676.w460342 w268332 (A.w087250 ℓ (T' v)).1 (A.w087250 ℓ (T v)).1 w449969]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (w322504.w553964 (T v) - w322504.w553964 (T' v))) := by
          rw [(A.w087250 ℓ (T v)).2, (A.w087250 ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show w268332.rel X w971503 ≤ w268332.rel X' w564293 + _
  calc w268332.rel X w971503 ≤ w268332.rel X (w971503 ⊔ X') + w268332.rel (w971503 ⊔ X') w971503 := w924590.w668624 _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (w322504.w553964 (T v) - w322504.w553964 (T' v))) + w268332.rel X' w564293 :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end w920300.w403676.w842836
