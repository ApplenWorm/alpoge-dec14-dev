import P.M31223
import P.M17221
import P.M09177

section

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : w322504.{0} ℚ} {N : w322504.{0} 𝔽}

private theorem w565399 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    v110816 b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [v110816]
  · simp [v110816, h]

private theorem w223943 {ι κ : Type} (f : κ → ι) :
    v110816 b (w996693 𝔽 f) = w996693 ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [v110816, w996693]
    · simp [v110816, w996693, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [v110816, w996693, h]

private theorem w448984 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (v747052.Sub.v361912 fun _ : n => U).map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ v747052.Sub.v361912 fun _ :
        n => U := by
  rw [w565399]
  exact w898840.w571837 _ U

omit [Algebra ℚ 𝔽] in
private theorem w807979 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018, v834731]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem w083727 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace w558936
variable (st : w558936 b M N) [Nonempty n]

omit [Nonempty n] in
private theorem w975706 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (w807979 S a)

include st in
private theorem w743783 {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : w322504.w553964 (S ⊓ T) = w322504.w553964 S := by
    have e := congrArg w322504.w553964 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.w553964, st.w553964] at e
    exact mul_left_cancel₀ (w083727 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (w322504.w367611 lt).ne
  · exact inf_eq_left.1 eq

private theorem w792893 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.w743783.1 h.le) (st.w743783.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem w278577 {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem w274099 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = v747052.Sub.v361912 fun _ :
    n => U := by
  classical exact st.w069986 _ (w448984 U)

omit [Nonempty n] in
private theorem v134199 (φ : M.tov747052.Hom M.tov747052) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.w069986 _ fun a => ?_
  rw [← φ.w169061]
  exact φ.mono (st.w975706 S a)

private def v973109 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (v747052.Sub.v361912 fun _ : n => U)
  monotone' U V h := st.w743783.1 (by
    rw [st.w278577 (st.w274099 U), st.w278577 (st.w274099 V)]
    exact v747052.Sub.v571246 fun _ => h)

private theorem w186305 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.v973109 ι U) = v747052.Sub.v361912 fun _ : n => U :=
  st.w278577 (st.w274099 U)

private def w180283 (φ : M.tov747052.Hom M.tov747052) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem w441326 (φ : M.tov747052.Hom M.tov747052) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.w180283 φ ι S) = φ.app _ (st.e ι S) :=
  st.w278577 (st.v134199 φ S)

private def v412612 (φ : M.tov747052.Hom M.tov747052) : N.tov747052.Hom N.tov747052 where
  app ι _ :=
    { toFun := st.w180283 φ ι
      map_sup' := fun S T => st.w792893 (by simp only [map_sup, w441326])
      map_inf' := fun S T => st.w792893 (by simp only [map_inf, w441326])
      map_top' := st.w792893 (by simp only [map_top, w441326])
      map_bot' := st.w792893 (by simp only [map_bot, w441326]) }
  w169061 t S := st.w792893 (by
    show st.e _ (st.w180283 φ _ (S.map t)) = st.e _ ((st.w180283 φ _ S).map t)
    simp only [st.map, w441326, φ.w169061])
  w884161 t S := st.w792893 (by
    show st.e _ (st.w180283 φ _ (S.v663963 t)) = st.e _ ((st.w180283 φ _ S).v663963 t)
    simp only [st.comap, w441326, φ.w884161])

private theorem w997709 (φ : M.tov747052.Hom M.tov747052) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.v412612 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.w441326 φ S

private def v492508 {G : Type} [Group G] (a : v747052.w696799 G M.tov747052)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 ((a.hom g).app ι S) = w322504.w553964 S) :
        w322504.w696799 G N where
  hom g := st.v412612 (a.hom g)
  one ι _ S := st.w792893 (by rw [w997709, a.one])
  mul g h ι _ S := st.w792893 (by simp only [w997709, a.mul])
  w553964 g ι _ S := mul_left_cancel₀ (w083727 (n := n))
      (by rw [← st.w553964, ← st.w553964, w997709, hlg])

private theorem w410423 {ι : Type} [Fintype ι] (U : M.Sub ι) : w322504.w553964 (st.v973109 ι U) =
    w322504.w553964 U := by
  refine mul_left_cancel₀ (w083727 (n := n)) ?_
  rw [← st.w553964, w186305, w322504.w476142]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem v040355 {ι : Type} [Fintype ι] : st.v973109 ι ⊤ = ⊤ :=
  st.w792893 (by rw [w186305, v747052.Sub.w003661, map_top])

private theorem w211131 {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.v973109 ι (U ⊓ V) = st.v973109 ι U ⊓ st.v973109 ι V :=
  st.w792893 (by rw [map_inf (st.e ι), w186305, w186305, w186305]; exact v747052.Sub.w110780
                       (fun _ => U) fun _ => V)

private theorem w717030 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (v747052.Sub.v361912 fun i => st.v973109 Unit (U i)) = v747052.Sub.v361912 fun _ : n =>
        v747052.Sub.v361912 U := by
  rw [v747052.Sub.v288430, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.w186305, w223943]
  refine v747052.Sub.ext fun x => ?_
  simp only [v747052.Sub.w257107, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    v747052.Sub.w336600, v747052.Sub.v089462, Function.comp_apply]
  exact forall_comm

private theorem w999409 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * w322504.w553964 (⨆ i, v747052.Sub.v345744 (fun r => v r i) (st.v973109 Unit (U i))) =
      w322504.w553964 (⨆ p : κ × n, v747052.Sub.v345744 (fun r => v110816 b v r p) (U p.1)) := by
  rw [w322504.w191203, ← st.w553964, st.map, st.w717030]
  exact congrArg w322504.w553964 (w898840.w978505 b v U)

private theorem v735729 (A : w058570 ℚ) (st : w558936 b A.M N) :
    A.v660065 N (st.v973109 Unit) (st.v492508 A.act A.w610832) where
  w553964 := st.w410423
  top := st.v040355
  act g S := st.w792893 (by
    show st.e _ ((st.v412612 (A.act.hom g)).app Unit (st.v973109 Unit S)) = _
    rw [w997709, w186305, w186305, v747052.Hom.w683917])
  pair _ _ _ _ a a' := by
    rw [← w211131, w322504.w230914, w322504.w230914, w410423]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (w083727 (n := n)) (by
    rw [st.w999409, st.w999409]
    exact A.power c (v110816 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end w558936
end Stable

theorem w652110 : w195214 := by
  intro w050415 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := w050415 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (w558936.v735729 A st).v452872
           st := st
           act := fun g _ _ S => st.w997709 (A.act.hom g) S
           ext := st.v973109
           w196184 := fun _ _ U => st.w186305 U
           step := fun _ _ => rfl }⟩

end w439130.w906888

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

universe u

section w933226
variable {K G T : Type} [Field K] [CommRing G]

private theorem w812752 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra w713276
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w713276)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def w560940 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : w322504.{u} K}

private theorem w197045 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (w512847 : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (w560940 s R) = v747052.Sub.v361912 fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), v089970 M.W (R τ) x = fun k => v089970 M.W (w560940 s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact v747052.Sub.v089462.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => v747052.Sub.v501117.1 (v747052.Sub.v089462.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        v089970 M.W (R τ) w = (if τ = σ then (1 : K) else 0) • v089970 M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, v089970 M.W (R τ) w = v τ • v089970 M.W (R τ) (z σ) := by
        intro v w573381
        induction w573381 using Submodule.span_induction with
        | mem v w573381 =>
          obtain ⟨a, rfl⟩ := w573381
          exact ⟨v089970 M.W (ρ a) (z σ), w512847 a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← w963817, hR, w744018]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ w573381 hv' =>
          obtain ⟨w, hw, e⟩ := w573381
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ w573381 =>
          obtain ⟨w, hw, e⟩ := w573381
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [w812752 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem w138305 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (w512847 : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (v747052.Sub.v361912 fun τ : s => Z'.map (R τ)) (v747052.Sub.v361912 fun τ : s => Z.map (R τ)) :=
        (w924590.w867298 _ _ _).symm
    _ = M.rel (Z'.map (w560940 s R)) (Z.map (w560940 s R)) := by
        rw [w197045 s χ hχ R ρ hR hZ', w197045 s χ hχ R ρ hR w512847]
    _ ≤ M.rel Z' Z := w924590.w112482 _ _ _ _

end w933226

section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem w504564 {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    v110816 b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [v110816]
  · simp [v110816, h]

private theorem w199151 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : w837720 L (s * t) = w837720 L s * w837720 L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem w744062 {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    v110816 b (w837720 𝔽 t) = w837720 ℚ (w499643 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [v110816, w499643, w837720, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem w361801 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem w188973 {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    v110816 b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        w837720 ℚ (v110816 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [w504564, w837720, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← w361801 hb]
    push_cast
    rfl
  · simp

private theorem w361957 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    v110816 ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * w499643 (Fin (finrank ℚ 𝔽)) t =
      w499643 (Fin (finrank ℚ 𝔽)) t * v110816 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, w504564, w499643, mul_comm]

private theorem w319668 (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    w306335 ω π κ * w837720 (w637941 π.1) (v110816 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.v163401 a • w306335 ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.v163401 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : w637941 π.1) =
      π.v163401 a * π.v163401 (ω j) := by
    have h1 : ∀ j', π.v163401 (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : w637941 π.1) =
        π.v163401 ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, w306335, w504564, w837720, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, w306335, w504564, w837720, h]

private theorem w923851 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    w837720 (w637941 π.1) t * w306335 ω π ι =
        w306335 ω π κ * w837720 (w637941 π.1) (w499643 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, w306335, w499643, w837720, mul_comm]

end Extension

section Stable
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω)

private theorem w358074 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (w837720 ℚ (v110816 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← w188973 E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018, v834731]
  exact U.1.smul_mem _ hx

private theorem w601735 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (w837720 (w637941 P) (v110816 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.w738573 P _ _).1.trans ((A.red P).monotone (w358074 E U a))

end Stable

theorem w802726 : w825581 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (w837720 𝔽 t)) =
      (E.st.e ι S).map (w837720 ℚ (w499643 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, w744062]
  refine le_trans ?_ (A.w738573 P (w499643 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* v608917 P, E.v040221 ⟨P, τ⟩ (S.map (w837720 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (w837720 ℚ (w499643 (Fin (finrank ℚ 𝔽)) t)))).map
          (w306335 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [w493996.v040221, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* v608917 P, (E.v040221 ⟨P, τ⟩ S).map (w837720 _ t) =
      ((A.red P (E.st.e ι S)).map (w837720 (w637941 P) (w499643 (Fin (finrank ℚ 𝔽)) t))).map
          (w306335 ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [w493996.v040221, v747052.Sub.v708928, v747052.Sub.v708928, w923851]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (w837720 ℚ (w499643 (Fin (finrank ℚ 𝔽)) t)))).map
      (w837720 (w637941 P) (v110816 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (w837720 ℚ (w499643 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact w601735 E P _ a
  have w512847 : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (w837720 (w637941 P) (w499643 (Fin (finrank ℚ 𝔽)) t))).map
      (w837720 (w637941 P) (v110816 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (w837720 (w637941 P) (w499643 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [v747052.Sub.v708928, ← w199151, w361957, w199151, ← v747052.Sub.v708928]
    exact v747052.Sub.v146988 _ (w601735 E P S a)
  refine w138305 s (fun τ => Pair.v163401 ⟨P, τ⟩) ?_ (fun τ => w306335 ω ⟨P, τ⟩ κ)
    (fun a => w837720 (w637941 P) (v110816 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => w319668 ⟨P, τ⟩ a)
    w512847 hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end w439130.w906888

end

end
