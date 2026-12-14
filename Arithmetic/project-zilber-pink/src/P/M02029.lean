import P.M50717
import P.M59355
import P.M30325
import P.M15518

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
open NormedSpace (exp)
variable {n m r : ℕ} {L : w148367 n} {L' : w148367 m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : w295602 n ℝ}
  {J' : w295602 m ℝ} {U : w508236 n}

theorem w021289 {y : w295602 n ℝ} : v337716 y ∈ v015092 U ↔ y ∈ w398963 U :=
  ⟨fun a => w990276.2 fun φ => w101330.1 a (φ ∘ₗ reLm.restrictScalars ℚ),
    fun a => w101330.2 fun φ => w990276.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem w259228 (σ : w509195) : ∀ v ∈ v015092 U, S σ v ∈ v015092 U := fun _ u => Submodule.mem_comap.1 ((Submodule.span_le (p := (v015092 U).comap (S σ))).2
  (by rintro _ ⟨x, a, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨x, a, (w111301 σ x).symm⟩)) u)
open scoped Matrix.Norms.Operator in
theorem w812465 {φ : Matrix (Fin n) (Fin m) ℝ} {M : w427199 m ℝ} {N : w427199 n ℝ} (h : φ * M = N * φ) : φ * exp M = exp N * φ := by
  have p : ∀ s : ℕ, φ * M ^ s = N ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)
  refine a.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map (Matrix.addMonoidHomMulRight φ)
    (continuous_id.matrix_mul continuous_const) using 1
  exacts [funext fun s => by simp [p], rfl]

theorem w865828 {Φ : Matrix (Fin n) (Fin m) ℝ} (h : J ∈ w715738 L) (h' : J' ∈ w715738 L') (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad L ℝ (Φ *ᵥ x) * Φ) (z : ad L ℝ (J - Φ *ᵥ J') * Φ = 0) {q : ℝ} (q0 : 0 < q)
    (k : Φᵀ * w825663 L ℝ * Φ = q • w825663 L' ℝ) {V : Submodule ℝ (w295602 n ℝ)} (w484899 : ∀ x, x ∈ V ↔ ∃ y, Φ *ᵥ y = x) :
    (fun y => J + Φ *ᵥ (y - J')) '' v202846 L' J' = {x ∈ v202846 L J | x - J ∈ V} := by
  have hb : ∀ x y, Φ *ᵥ ad L' ℝ x *ᵥ y = ad L ℝ (Φ *ᵥ x) *ᵥ Φ *ᵥ y := fun x y => by rw [mulVec_mulVec, hr, mulVec_mulVec]
  have z' : ∀ x, ad L ℝ (Φ *ᵥ x) *ᵥ (J - Φ *ᵥ J') = 0 := fun x => by rw [w605519, mulVec_mulVec, z, zero_mulVec, neg_zero]
  have e : Φ * ad L' ℝ J' = ad L ℝ J * Φ := by rwa [w550753, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have w368920 : Φ * w178655 L' J' = w178655 L J * Φ := by
    rw [w178655, w178655, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
      e, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ fun x ⟨a, b⟩ => ?_
  · rintro _ ⟨y, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (w062206 h').1.le a
    obtain ⟨Y, -, d, -⟩ := w858976 h' c
    refine ⟨?_, (w484899 _).2 ⟨_, (add_sub_cancel_left _ _).symm⟩⟩
    have := w790402 ((z' Y).trans (zero_smul ℝ _).symm)
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← w812465 (hr Y), ← mulVec_mulVec, ← d] at this
    convert w421469 (Φ *ᵥ Y) (mem_connectedComponentIn h : J ∈ v202846 L J) using 1
    beta_reduce
    rw [mulVec_sub, eq_add_of_sub_eq this]; abel
  · obtain ⟨c, d, rfl⟩ := (w062206 h).1.le a
    obtain ⟨c, rfl⟩ := (w484899 c).1 ((w841616 (D := ⟨n, L, J, h⟩) h d (fun u s v t => by
      obtain ⟨u, rfl⟩ := (w484899 u).1 s
      obtain ⟨v, rfl⟩ := (w484899 v).1 t
      exact (w484899 _).2 ⟨_, hb u v⟩) fun u s => by
      obtain ⟨u, rfl⟩ := (w484899 u).1 s
      exact (w484899 _).2 ⟨ad L' ℝ J' *ᵥ u, by rw [mulVec_mulVec, e, mulVec_mulVec]⟩).1 b)
    obtain ⟨w, hw⟩ := (w484899 _).1 b
    have m : c ∈ w283160 L' J' := ⟨inj (by rw [mulVec_mulVec, w368920, ← mulVec_mulVec, d.1, mulVec_neg]), by
      have := (d.2.conjTranspose_mul_mul_same inj).smul (inv_pos.2 q0)
      rwa [conjTranspose_eq_transpose_of_trivial, w581521.L.w814766, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, ← hr, Matrix.one_mul,
        show Φ - Φ * ad L' ℝ c = Φ * (1 - ad L' ℝ c) by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc _ Φ, Matrix.neg_mul,
        Matrix.mul_assoc _ _ Φ, ← w368920, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, smul_mul_assoc,
        ← smul_neg, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
    refine ⟨J' + w, (w062206 h').1.ge ⟨c, m, ((w392670 m).2 (inj ?_)).symm⟩, by simp [hw]⟩
    have s := (w392670 (z := J) d).1 rfl
    have t := z' c
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sub, hb, hw] at s t ⊢
    linear_combination (norm := module) s + (2 : ℝ) • t

theorem w086566 (σ : w509195) (x y : w295602 n ℂ) : S σ x ⬝ᵥ w825663 L ℂ *ᵥ S σ y = σ (x ⬝ᵥ w825663 L ℂ *ᵥ y) :=
  show (σ ∘ x) ⬝ᵥ w825663 L ℂ *ᵥ (σ ∘ y) = _ by simp [w825663, mulVec, dotProduct]
theorem w990561 (x y : w295602 n ℝ) : ((x ⬝ᵥ w825663 L ℝ *ᵥ y : ℝ) : ℂ) = v337716 x ⬝ᵥ w825663 L ℂ *ᵥ v337716 y := by simp [v337716, w825663, mulVec, dotProduct]
theorem v455516 (P : w290982 L' J' E A ⊤) {φ : Matrix (Fin n) (Fin m) ℤ} (inj : Function.Injective (w977481 φ).mulVec)
    (hm : ∀ x y, w977481 φ *ᵥ B L' x y = B L (w977481 φ *ᵥ x) (w977481 φ *ᵥ y)) : ∃ q : ℚ, 0 < q ∧ (w041377 φ)ᵀ * w825663 L ℝ * w041377 φ = q • w825663 L' ℝ := by
  have t := w881442 P
  let o : Fin r := ⟨0, P.w133764.2⟩
  have hf : B L' (B L' (P.e o) (P.f o)) (P.f o) = -(2 : ℂ) • P.f o := by rw [t.v229546, t.two]; simp
  obtain ⟨N', a⟩ := w607811 rfl (t.v273172 o) hf (t.e0 o)
  obtain ⟨N, b⟩ := w607811 (hm (P.e o) (P.f o)).symm (by rw [← hm, t.v273172, mulVec_smul]) (by rw [← hm, hf, mulVec_smul])
    fun z => t.e0 o (inj (z.trans (mulVec_zero _).symm))
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℂ) * (N' + 4 : ℕ) = (N + 4 : ℕ) := ⟨(N + 4 : ℕ) / (N' + 4 : ℕ), by positivity, by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]⟩
  obtain ⟨β, hβ⟩ : ∃ β : w295602 m ℂ →ₗ[ℂ] w295602 m ℂ →ₗ[ℂ] ℂ, ∀ x y,
      β x y = (w977481 φ *ᵥ x) ⬝ᵥ w825663 L ℂ *ᵥ w977481 φ *ᵥ y - q * x ⬝ᵥ w825663 L' ℂ *ᵥ y :=
    ⟨toBilin' ((w977481 φ)ᵀ * w825663 L ℂ * w977481 φ - (q : ℂ) • w825663 L' ℂ), fun x y => by
      rw [toBilin'_apply', sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, vecMul_transpose, smul_eq_mul]⟩
  have := v870094 (β := β) (fun x u v => by rw [hβ, hβ, hm, hm, w532108, w532108, w532108, w532108, w519622, w519622]; ring) P
    (fun x y => by rw [hβ, hβ, w198395, w198395 x]) (fun σ x z => LinearMap.ext fun y => by
      rw [← w233855 σ y, hβ, ← w422004, ← w422004, w086566, w086566, ← map_ratCast σ q, ← map_mul, ← map_sub, ← hβ, z]; simp) (o := o)
    (by rw [hβ, a, b, hq, sub_self])
  refine ⟨q, q0, w581521.L.w307637 fun u v => ofReal_injective ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, Rat.smul_def, ofReal_mul,
    w990561, w990561, w169012, w169012, ofReal_ratCast, ← sub_eq_zero, ← hβ, this, LinearMap.zero_apply]

theorem w951927 (s : Lie.Sub L (v015092 U)) : ∃ (m : ℕ) (L' : w148367 m) (φ : Matrix (Fin n) (Fin m) ℤ) (ψ : w295602 n ℂ →ₗ[ℂ] w295602 m ℂ),
    (∀ x y, w977481 φ *ᵥ B L' x y = B L (w977481 φ *ᵥ x) (w977481 φ *ᵥ y)) ∧ (∀ x, w684624 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (∀ x, w977481 φ *ᵥ x ∈ v015092 U) ∧
      (∀ x, ψ (w977481 φ *ᵥ x) = x) ∧ (∀ v ∈ v015092 U, w977481 φ *ᵥ ψ v = v) ∧ (∀ σ v, S σ (ψ v) = ψ (S σ v)) ∧ ∀ v, w231743 E v → w231743 E (ψ v) := by
  let ι : w295602 n ℤ →ₗ[ℤ] w295602 n ℂ := ((Int.castAddHom ℂ).compLeft (Fin n)).toIntLinearMap
  have w277309 : ∀ x : w295602 n ℤ, v930430 x ∈ v015092 U ↔ w684624 x ∈ U := fun x => by
    rw [← w619814, ← w021289, show v337716 (w729349 (w684624 x)) = v930430 x from funext fun i => by simp [v337716, w729349, w684624, v930430]]
  obtain ⟨m, L', Θ, a, b, c⟩ := w502884 (L' := L) (Λ := (((v015092 U).restrictScalars ℤ).comap ι).map ι)
    ((IsNoetherian.noetherian _).map _) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, show v930430 (ad L ℤ x *ᵥ y) ∈ v015092 U by rw [w045670]; exact s _ u _ v, w045670 x y⟩)
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (w856003 j)⟩
  obtain ⟨φ, hφ⟩ := v152324 (Θ := 1) Θ.mulVecLin fun j => (d j).imp fun x u => (one_mulVec _).trans u.2
  obtain rfl : w977481 φ = Θ := ext_iff_mulVec.2 fun v => (one_mulVec _).symm.trans (hφ v)
  have w174531 : Function.Injective (v930430 (n := n)) := fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have la : ∀ x, w684624 x ∈ U ↔ ∃ y, x = φ *ᵥ y := fun x => ⟨fun u => ((b _).1 ⟨x, (w277309 x).2 u, rfl⟩).imp fun y e =>
    w174531 (e.symm.trans (w099627 φ y).symm), fun ⟨y, e⟩ => by
      obtain ⟨z, u, v⟩ := (b _).2 ⟨y, rfl⟩
      exact (w277309 x).1 (by rw [e, w099627, ← v]; exact u)⟩
  obtain ⟨ψ, hψ⟩ := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin.exists_leftInverse_of_injective (eq_bot_iff.2 fun x (u : _ *ᵥ x = 0) => by
    obtain ⟨e, y, e0, w223984, y2⟩ := den x
    obtain rfl : y = 0 := a (show w977481 φ *ᵥ v930430 y = w977481 φ *ᵥ v930430 0 by
      rw [y2, mulVec_smul, ← w728465, u, ← w099627, mulVec_zero]; exact funext fun i => by simp [v083616, v930430])
    exact funext fun i => by simpa [w684624, e0] using congrFun w223984 i)
  have k : ∀ x, (LinearMap.toMatrix' ψ).map (Rat.castHom ℂ) *ᵥ w977481 φ *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, show w977481 φ = (φ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_toLin' (φ.map _), ← LinearMap.toMatrix'_comp, toLin'_apply', hψ]
    simp
  refine ⟨m, L', φ, mulVecLin _, c, la, fun x => ?_, k, fun v u => ?_, fun σ v => (w768181 σ v _).trans
    (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _)), fun v u i => show ∑ j, ((_ : ℚ) : ℂ) * v j ∈ E from
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem E _) (u j)⟩
  · exact w534255 (fun j => (d j).elim fun _ u => Set.mem_of_eq_of_mem u.2.symm u.1) x
  · obtain ⟨x, rfl⟩ := (Submodule.span_le (p := LinearMap.range (w977481 φ).mulVecLin)).2 (Set.image_subset_iff.2 fun x u => by
      obtain ⟨e, y, e0, w223984, y2⟩ := den x
      obtain ⟨z, rfl⟩ := (la y).1 (w223984 ▸ U.smul_mem _ u)
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 e0)).1 ⟨v930430 z, (w099627 φ z).symm.trans y2⟩) u
    exact congrArg _ (k x)

theorem w063280 (h : J ∈ w715738 L) (P : w290982 L J E A U) : ∃ (m : ℕ) (L' : w148367 m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ w715738 L',
    (v200799 L L' φ ∧ ad L ℝ (J - w041377 φ *ᵥ J') * w041377 φ = 0 ∧ (∀ x, w684624 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧
      (fun y => J + w041377 φ *ᵥ (y - J')) '' v202846 L' J' = {x ∈ v202846 L J | x - J ∈ w398963 U} ∧
      (∃ q : ℚ, 0 < q ∧ (w041377 φ)ᵀ * w825663 L ℝ * w041377 φ = q • w825663 L' ℝ) ∧ ∃ P' : w290982 L' J' E A ⊤, P'.μ = P.μ ∧ (P.v359527 → P'.v359527)) ∧
    Function.Injective (w977481 φ).mulVec ∧ (∀ x y, w977481 φ *ᵥ B L' x y = B L (w977481 φ *ᵥ x) (w977481 φ *ᵥ y)) ∧
      (∀ y, w977481 φ *ᵥ B L' (v337716 J') y = B L (v337716 J) (w977481 φ *ᵥ y)) ∧ ∀ v, v ∈ v015092 U ↔ ∃ x, w977481 φ *ᵥ x = v := by
  have t := w881442 P
  have s : Lie.Sub L (v015092 U) := P.gen.1.1
  have w470490 := fun σ i => w259228 σ _ (w329597 P (w706950 i))
  have w187845 := fun i => w329597 P (w582439 i)
  have w887069 : ∀ w ∈ v015092 U, B L (v337716 J) w ∈ v015092 U := fun w a => (gen P (w107538 s s (v337716 J)) (fun σ i => ⟨w470490 σ i,
    Submodule.mem_comap.2 (by rw [w375690]; exact Submodule.smul_mem _ _ (w470490 σ i))⟩) a).2
  have w481399 : ∀ w ∈ v015092 U, (∀ x ∈ v015092 U, B L w x = 0) → w = 0 := fun w a b => v253188 h (w259228 w391106) w887069 w a fun x c => by
    have k : ∀ x ∈ v015092 U, ∀ y, toBilin' (w825663 L ℂ) w (B L x y) = 0 := fun x c y => by
      rw [toBilin'_apply', w532108, ← neg_eq_zero, ← w519622, ← w532108, v365672, b x c, neg_zero, zero_dotProduct]
    refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := v015092 U ⊓ LinearMap.ker (toBilin' (w825663 L ℂ) w))
      (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨w470490 σ i, ?_⟩) c).2
    have := k _ (w259228 σ _ (w329597 P (w073974 (w706950 i) (w582439 i)))) (S σ (P.e i))
    rw [← w474321, t.v273172, w768669, map_smul, map_ofNat] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨u, u1, w780697⟩ := v989340 h (w259228 w391106) w887069 s w887069
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at w780697
  obtain ⟨m, L', φ, ψ, hm, la, mU, w997924, w693812, w587725, w807749⟩ := w951927 (E := E) s
  have inj : Function.Injective (w977481 φ).mulVec := Function.LeftInverse.injective w997924
  obtain ⟨J', w513829⟩ := v029958 ((w587725 w391106 u).trans (congrArg ψ (sub_eq_zero.1 (w481399 _ (sub_mem (w259228 w391106 u u1) u1) fun x a => by
    rw [map_sub, LinearMap.sub_apply, ← w780697 x a, ← w566658 x, ← w474321, ← w780697 _ (w259228 w391106 x a), w474321, w434389, sub_self]))))
  have hj : ∀ y, w977481 φ *ᵥ B L' (v337716 J') y = B L (v337716 J) (w977481 φ *ᵥ y) := fun y => by rw [hm, w513829, w693812 u u1, w780697 _ (mU y)]
  have h' : J' ∈ w715738 L' := w963125 {()} (Θ := fun _ => w977481 φ) h (fun _ _ _ => star_intCast _) (fun _ => hm) (fun _ => hj)
    (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans (mulVec_zero _).symm)) fun x a => inj ((w481399 _ (mU x) fun v b => by
      rw [← w693812 v b, ← hm, a, mulVec_zero]).trans (mulVec_zero _).symm)
  have be : ∀ σ i, w977481 φ *ᵥ S σ (ψ (P.e i)) = S σ (P.e i) := fun σ i => by rw [w587725, w693812 _ (w470490 σ i)]
  have w747348 : ∀ i, w977481 φ *ᵥ ψ (P.e i) = P.e i := be (.refl ℂ)
  have w583709 := fun i => w693812 _ (w187845 i)
  have i0 : ∀ x, w977481 φ *ᵥ x = 0 → x = 0 := fun x a => inj (a.trans (mulVec_zero _).symm)
  have w942729 : ∀ W : Submodule ℂ (w295602 m ℂ), Lie.Sub L' W → Lie.Sub L (W.map (w977481 φ).mulVecLin) := by
    rintro W w _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, w x a y b, hm x y⟩
  have w601501 : ∀ (W : Submodule ℂ (w295602 m ℂ)) x, w977481 φ *ᵥ x ∈ W.map (w977481 φ).mulVecLin → x ∈ W := fun W x ⟨y, a, b⟩ => inj b ▸ a
  have w504903 : ∀ x, x ∈ v015092 (⊤ : w508236 m) := fun x => w101330.2 fun _ => trivial
  let P' : w290982 L' J' E A ⊤ := ⟨ψ ∘ P.e, ψ ∘ P.f, P.c, P.μ, P.w133764, fun i => ⟨fun z => t.e0 i ((w747348 i).symm.trans
      ((congrArg _ z).trans (mulVec_zero _))), fun k => ⟨w807749 _ (t.w470490 i) k, w807749 _ (t.w187845 i) k⟩,
      (w587725 w391106 _).trans ((congrArg ψ (t.w302158 i)).trans (map_smul _ _ _))⟩, fun i j => ⟨(inj (show _ *ᵥ B L' (B L' (ψ _) (ψ _)) (ψ _) = _ *ᵥ _ • ψ _ by
        rw [hm, hm, mulVec_smul, w747348, w747348, w583709, t.he])).trans (Int.cast_smul_eq_zsmul ℂ _ _),
      fun d => i0 (B L' (ψ _) (ψ _)) (by rw [hm, w747348, w583709, t.w160708 i j d])⟩,
    fun σ i => inj (show _ *ᵥ B L' _ (S σ (ψ _)) = _ *ᵥ _ • S σ (ψ _) by rw [hj, mulVec_smul, be, w375690]),
    fun σ i j => i0 (B L' (S σ (B L' (ψ _) (ψ _))) (B L' (ψ _) (ψ _))) (by
      rw [hm, ← w422004, hm, hm, w747348, w747348, w583709, w583709]; exact P.tor σ i j), ⟨⟨fun _ _ _ _ => w504903 _, fun _ _ => w504903 _⟩,
    fun W w x _ => w601501 W x (gen P (w942729 W w.1) (fun σ i => ⟨_, w.2 σ i, be σ i⟩) (mU x))⟩,
    fun W w247127 w187560 σ i j => w601501 W (B L' (S σ (ψ _)) (ψ _)) (by
      rw [hm, be, w747348]; exact P.w001567 _ (w942729 W w247127) (fun i => ⟨⟨_, (w187560 i).1, w747348 i⟩, _, (w187560 i).2, w583709 i⟩) σ i j)⟩
  obtain ⟨q, q0, hq⟩ := v455516 P' inj hm
  have w174531 : ∀ k, Function.Injective (v930430 (n := k)) := fun _ _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have z : ad L ℝ (J - w041377 φ *ᵥ J') * w041377 φ = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, w550753, sub_mulVec, zero_mulVec, sub_eq_zero]
    exact w369817 (by simp only [w442634, w169012, ← hm, hj])
  refine ⟨m, L', φ, J', h', ?_, inj, hm, hj, fun v => ⟨fun a => ⟨_, w693812 v a⟩, fun ⟨x, a⟩ => by rw [← a]; exact mU x⟩⟩
  exact ⟨⟨(LinearMap.finrank_range_of_inj (f := φ.mulVecLin) fun x y e => w174531 _ (inj ((w099627 φ x).symm.trans
    ((congrArg v930430 e).trans (w099627 φ y))))).trans (Module.finrank_fin_fun ℤ), fun x => ext_iff_mulVec.2 fun y => w174531 _ (by
      simp only [← mulVec_mulVec, w045670, w099627 φ, hm])⟩, z, la, w865828 h h' (fun x y e => w369817 (inj ((w169012 φ x).symm.trans
    ((congrArg v337716 e).trans (w169012 φ y))))) (fun x => ext_iff_mulVec.2 fun y => w369817 (by simp only [← mulVec_mulVec, w442634, w169012, hm]))
    z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) fun x => ⟨fun a => (v029958 ((w587725 w391106 _).trans
      (congrArg ψ (w434389 x)))).imp fun y e => w369817 (by rw [w169012, e, w693812 _ (w021289.2 a)]), fun ⟨y, e⟩ => w021289.1 (by rw [← e, w169012]; exact mU _)⟩,
    ⟨q, q0, hq⟩, P', rfl, fun F σ => (F σ).imp_right fun a i j => ⟨i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, w747348]; exact (a i j).1),
      i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, w583709]; exact (a i j).2)⟩⟩
theorem w852375 : w122655 := fun _ _ _ h _ _ _ _ P _ =>
  let ⟨m, L', φ, J', a, b, _⟩ := w063280 h P
  ⟨m, L', φ, J', a, b⟩

end w581521.LT.A
