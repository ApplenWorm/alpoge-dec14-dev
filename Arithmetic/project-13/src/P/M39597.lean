import P.M31223

open scoped BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

namespace w649806

private theorem w073068 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem w672750 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    w837720 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem w361061 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : w837720 R (w996693 ℤ f) =
    w996693 R f :=
  w973575 (Int.castRingHom R) f

private theorem w385996 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    w837720 R (Matrix.transpose (w996693 ℤ f)) = Matrix.transpose (w996693 R f) := by
  show (Matrix.transpose (w996693 ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (w361061 R f)

private theorem w057119 (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    w996693 R e.symm * w996693 R e = 1 := by
  rw [w970506, e.self_comp_symm, w382120]

private theorem w544387 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    w996693 R e * w996693 R e.symm = 1 := by
  rw [w970506, e.symm_comp_self, w382120]

private theorem w735551 (A : v746865) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (w082701 : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (w837720 ℚ t)) = (A.red P X).map (w837720 _ t) := by
  refine le_antisymm ?_ (A.w738573 P t X).1
  have h := (A.w738573 P s (X.map (w837720 ℚ t))).1
  rw [v747052.Sub.v708928, ← w073068, hst, w672750, v747052.Sub.v117787] at h
  calc A.red P (X.map (w837720 ℚ t))
      = ((A.red P (X.map (w837720 ℚ t))).map (w837720 _ s)).map (w837720 _ t) := by
        rw [v747052.Sub.v708928, ← w073068, w082701, w672750, v747052.Sub.v117787]
    _ ≤ (A.red P X).map (w837720 _ t) := v747052.Sub.v146988 _ h

private theorem w977261 (A : v746865) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.v663963 (w996693 ℚ e)) = (A.red P Z).v663963 (w996693 _ e) := by
  classical
  rw [← v747052.Sub.w922803 (w057119 ℚ e) (w544387 ℚ e),
    ← v747052.Sub.w922803 (w057119 _ e) (w544387 _ e), ← w361061,
    w735551 A P (w544387 ℤ e) (w057119 ℤ e), w361061]

private theorem w223943 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : v110816 b (w996693 S f) =
        w996693 R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [v110816, w996693]
    · simp [v110816, w996693, h', Ne.symm h']
  · simp [v110816, w996693, h]

private theorem w745567 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (w637941 π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : v089970 W (w306335 ω π ι) x i = ∑ j,
        π.v163401 (ω j) • x (i, j) := by
  classical
  rw [w830422, Fintype.sum_prod_type]
  simp [w306335, ite_smul]

private theorem w439035 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : w637941 π.1) * π.v163401 (ω a) = π.v163401 y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem w319668 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    w306335 ω π κ * w837720 (w637941 π.1) (v110816 ω t) = t.map π.v163401 * w306335 ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [w306335, v110816, w837720, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← w439035 ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem w017457 {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : w493996 A.tow058570 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : v110816 E.b (v341367 t) = w837720 ℚ (v110816 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [v110816, v341367, w837720, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem w928038 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    v089970 W (Matrix.transpose (w996693 R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [w830422]
  by_cases h : j' = j
  · subst h; simp [w996693, Matrix.transpose_apply]
  · simp [w996693, Matrix.transpose_apply, h]

private theorem w923937 (A : v746865) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (v747052.Sub.v361912 fun _ : J => U) = v747052.Sub.v361912 fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine v747052.Sub.v089462.2 fun j => ?_
    have hU : (v747052.Sub.v361912 fun _ : J => U).map (w996693 ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [w491894]
      exact v747052.Sub.v089462.1 hy j
    have hle : (A.red P (v747052.Sub.v361912 fun _ : J => U)).map (w996693 _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← w361061]
      refine le_trans (A.w738573 P _ _).1 ((A.red P).monotone ?_)
      rwa [w361061]
    have := hle ⟨x, hx, rfl⟩
    rwa [w491894] at this
  · intro x hx
    have hx' : x = ∑ j, v089970 (A.res P).M.W (Matrix.transpose (w996693 (w637941 P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, w928038]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (w996693 ℚ fun i : ι => (i, j))) ≤ v747052.Sub.v361912 fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine v747052.Sub.v089462.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [w928038] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [w928038, h]
    have hle : (A.red P U).map (Matrix.transpose (w996693 _ fun i : ι => (i, j))) ≤
        A.red P (v747052.Sub.v361912 fun _ : J => U) := by
      rw [← w385996]
      refine le_trans (A.w738573 P _ _).1 ((A.red P).monotone ?_)
      rwa [w385996]
    exact hle ⟨_, v747052.Sub.v089462.1 hx j, rfl⟩

private theorem w320090 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : v747052.{0} (w637941 π.1)} (V : M.Sub Unit) :
    (v747052.Sub.v361912 fun _ : Fin (finrank ℚ 𝔽) => V).map (w306335 ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : v089970 M.W (w306335 ω π Unit) x = ∑ j, π.v163401 (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [w745567]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (v747052.Sub.v089462.1 hx j)
  · intro v w573381
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : w637941 π.1) • v p.1, v747052.Sub.v089462.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : w637941 π.1) w573381
    · funext i
      rw [w745567]
      calc ∑ j, π.v163401 (ω j) • ((ω.repr 1 j : ℤ) : w637941 π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : w637941 π.1) * π.v163401 (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [w439035, map_one, one_smul]

private theorem w099784 {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : w493996 A.tow058570 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.v040221 π (S.w530411 S' : E.B.M.Sub (ι ⊕ κ)) = (E.v040221 π S).w530411 (E.v040221 π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.w530411 S') = ((E.st.e ι S).w530411 (E.st.e κ S')).v663963 (w996693 ℚ e) := by
    rw [v747052.Sub.w747032, map_inf, E.st.comap, E.st.comap, w223943, w223943]
    ext x
    simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.w336600, v747052.Sub.w509559]
    rfl
  simp only [w493996.v040221]
  rw [hY, w977261, A.w099784]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := v747052.Sub.w509559.1 (v747052.Sub.w336600.1 hx)
    refine v747052.Sub.w509559.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [w745567, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', w573381, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact v747052.Sub.w336600.2 (v747052.Sub.w509559.2 ⟨hu, w573381⟩)
    · funext s
      rcases s with i | k
      · calc _ = v089970 _ (w306335 ω π ι) u i := by rw [w745567, w745567]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = v089970 _ (w306335 ω π κ) u' k := by rw [w745567, w745567]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end w649806

open w649806 in
theorem w988833 : w086621 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => w099784 E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [w493996.v040221]
    rw [E.act, A.w009409, ← ((A.res π.1).act.hom g).w169061]
  · simp only [w493996.v040221]
    rw [E.st.map, w017457]
    calc ((A.red π.1 (E.st.e ι S)).map (w306335 ω π ι)).map (t.map π.v163401)
        = ((A.red π.1 (E.st.e ι S)).map (w837720 _ (v110816 ω t))).map (w306335 ω π κ) := by
          rw [v747052.Sub.v708928, v747052.Sub.v708928, w319668]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (w837720 ℚ (v110816 ω t)))).map (w306335 ω π κ) :=
          v747052.Sub.v146988 _ (A.w738573 π.1 _ _).1
  · simp only [w493996.v040221]
    rw [E.w196184, w923937, w320090]

end w439130.w906888
