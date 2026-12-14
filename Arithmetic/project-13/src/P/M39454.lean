import P.M48605
import P.M09177
import P.M88240
import P.M49735

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem w554598 [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    v089970 W (t.map (algebraMap K K')) x = v089970 W t x := by
  funext k
  simp only [w830422, Matrix.map_apply, algebraMap_smul]

theorem w145806 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (v089970 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (v089970 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, w554598]

theorem w236144 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (v089970 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (v089970 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, w554598]

theorem w138959 (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem w891203 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (w837720 K t).map (algebraMap K K') = w837720 K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : w322504.{0} K')

@[reducible] def w846717 : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] w846717

theorem w626239 : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] w626239

def w751644 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem w894702 : w520108 K M.W (w751644 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, w145806 t B⟩
  w570603 t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.w570603 (t.map (algebraMap K K')) hC, w236144 t C⟩

def w822953 : v747052.{0} K := v747052.v376620 M.W (w751644 K M) (w894702 K M)

theorem w729284 {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (w822953 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def w394743 (ι : Type) [Fintype ι] : M.Sub ι ≃o (w822953 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(w729284 K M A.2).choose, (w729284 K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (w729284 K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w357738 (t : Matrix κ ι K) (B : M.Sub ι) :
    w394743 K M κ (B.map (t.map (algebraMap K K'))) = (w394743 K M ι B).map t :=
  Subtype.ext (w145806 t B.1)

theorem w533885 (t : Matrix κ ι K) (B : M.Sub κ) :
    w394743 K M ι (B.v663963 (t.map (algebraMap K K'))) = (w394743 K M κ B).v663963 t :=
  Subtype.ext (w236144 t B.1)

theorem w473142 (t : Matrix κ ι K) (A : (w822953 K M).Sub ι) :
    (w394743 K M κ).symm (A.map t) =
        ((w394743 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, w357738, OrderIso.apply_symm_apply]

theorem w677943 (t : Matrix κ ι K) (A : (w822953 K M).Sub κ) :
    (w394743 K M ι).symm (A.v663963 t) =
        ((w394743 K M κ).symm A).v663963 (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, w533885, OrderIso.apply_symm_apply]

theorem w056010 (B : M.Sub ι) (C : M.Sub κ) :
    w394743 K M (ι ⊕ κ) (B.w530411 C) = (w394743 K M ι B).w530411 (w394743 K M κ C) :=
  Subtype.ext <| by
    show (w357961.w530411 B.1 C.1).restrictScalars K =
        w357961.w530411 (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [w357961.w530411, Submodule.restrictScalars_inf, w138959]

theorem w512957 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    w394743 K M (ι × J) (v747052.Sub.v361912 B) = v747052.Sub.v361912 fun j => w394743 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, w138959]

variable (K M) in
abbrev w609463 {ι : Type} [Fintype ι] (A B : (w822953 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((w394743 K M ι).symm A) ((w394743 K M ι).symm B)

variable (K M) in
theorem w412517 : w433160 (w822953 K M) (w609463 K M) where
  w644840 h := M.w644840 ((w394743 K M _).symm.monotone h)
  w961613 A B := by simp only [w609463, map_inf, M.w961613]
  rel_add h h' := M.rel_add ((w394743 K M _).symm.monotone h)
      ((w394743 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [w609463, map_sup, w473142, w677943]
    exact M.rel_map _ _ _

variable (K M) in
theorem w231479 : w788805 (w924590.v376620 (w822953 K M) (w609463 K M)
    (w412517 K M)) where
  strict h := (w394743 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (w394743 K M _).symm (A n))
        ((w394743 K M _).symm.monotone.comp hA) h
      exact ⟨w394743 K M _ B, fun n => by simpa [w609463] using le n, by
          simpa [w609463] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (w394743 K M _).symm (A n))
        ((w394743 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨w394743 K M _ B, fun n => by simpa [w609463] using le n, by
          simpa [w609463] using lim⟩⟩
  fin := by simpa [w609463] using M.fin

variable (K M) in
def w213858 : w322504.{0} K :=
  w322504.v376620 (w924590.v376620 (w822953 K M) (w609463 K M) (w412517 K M))
      (w231479 K M)

variable (K M) in
def w279949 (ι : Type) [Fintype ι] : M.Sub ι ≃o (w213858 K M).Sub ι := w394743 K M ι

theorem w953670 (t : Matrix κ ι K) (B : M.Sub ι) :
    w279949 K M κ (B.map (t.map (algebraMap K K'))) = (w279949 K M ι B).map t :=
  w357738 t B

theorem w134464 (t : Matrix κ ι K) (B : M.Sub κ) :
    w279949 K M ι (B.v663963 (t.map (algebraMap K K'))) = (w279949 K M κ B).v663963 t :=
  w533885 t B

theorem w404422 (t : Matrix κ ι K) (A : (w213858 K M).Sub ι) :
    (w279949 K M κ).symm (A.map t) =
        ((w279949 K M ι).symm A).map (t.map (algebraMap K K')) :=
  w473142 t A

theorem w678492 (t : Matrix κ ι K) (A : (w213858 K M).Sub κ) :
    (w279949 K M ι).symm (A.v663963 t) =
        ((w279949 K M κ).symm A).v663963 (t.map (algebraMap K K')) :=
  w677943 t A

theorem w131206 (B : M.Sub ι) (C : M.Sub κ) :
    w279949 K M (ι ⊕ κ) (B.w530411 C) = (w279949 K M ι B).w530411 (w279949 K M κ C) :=
  w056010 B C

theorem w831269 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    w279949 K M (ι × J) (v747052.Sub.v361912 B) = v747052.Sub.v361912 fun j => w279949 K M ι (B j) :=
  w512957 B

theorem w301664 (A : (w213858 K M).Sub ι) :
    w322504.w553964 (M := w213858 K M) A = w322504.w553964 ((w279949 K M ι).symm A) := by
  show (M.rel ((w394743 K M ι).symm A) ((w394743 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem w208429 (B : M.Sub ι) : w322504.w553964 (M := w213858 K M) (w279949 K M ι B) =
    w322504.w553964 B := by
  rw [w301664, OrderIso.symm_apply_apply]

theorem w745578 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, v747052.Sub.v345744 (fun r => v r i) (w279949 K M Unit (U i)) : (w213858 K M).Sub ρ) =
      w279949 K M ρ (⨆ i, v747052.Sub.v345744 (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [w322504.w191203 (M := w213858 K M) v fun i => w279949 K M Unit (U i),
    w322504.w191203 (M := M) (v.map (algebraMap K K')) U, ← w831269, ← w953670]
  rfl

def w484464 {G : Type} [Group G] (a : w322504.w696799 G M) : w322504.w696799 G (w213858 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := w279949 K M ι ((a.hom g).app ι ((w279949 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      w169061 t A := by
        show w279949 K M _ ((a.hom g).app _ ((w279949 K M _).symm (A.map t))) =
          (w279949 K M _ ((a.hom g).app _ ((w279949 K M _).symm A))).map t
        rw [w404422, (a.hom g).w169061, w953670]
      w884161 t A := by
        show w279949 K M _ ((a.hom g).app _ ((w279949 K M _).symm (A.v663963 t))) =
          (w279949 K M _ ((a.hom g).app _ ((w279949 K M _).symm A))).v663963 t
        rw [w678492, (a.hom g).w884161, w134464] }
  one ι _ A := by
    show w279949 K M ι ((a.hom 1).app ι ((w279949 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show w279949 K M ι ((a.hom (g * h)).app ι ((w279949 K M ι).symm A)) =
      w279949 K M ι ((a.hom g).app ι ((w279949 K M ι).symm
        (w279949 K M ι ((a.hom h).app ι ((w279949 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  w553964 g ι _ A := by
    show w322504.w553964 (M := w213858 K M)
        (w279949 K M ι ((a.hom g).app ι ((w279949 K M ι).symm A))) = _
    rw [w208429, a.w553964, w301664]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : w058570 ℚ} {T : v556251}
  {b : w530795 A.M T}

theorem w088827 (r : v760493 A b K') :
    r.res.v660065 (w213858 K r.res.M)
        ⟨w279949 K r.res.M Unit, (w279949 K r.res.M Unit).monotone⟩
      (w484464 (⟨r.res.act, r.res.w610832⟩ : w322504.w696799 (w354531 v642603) r.res.M)) where
  w553964 := w208429
  top := (w279949 K r.res.M Unit).map_top
  act g S := by
    show w279949 K _ Unit ((r.res.act.hom g).app Unit
        ((w279949 K _ Unit).symm (w279949 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show w322504.w553964 (w279949 K _ Unit _ ⊓ w279949 K _ Unit _) = w322504.w553964 _
    rw [← map_inf, w208429]
  power c _ _ _ _ v x a hx := by
    show w322504.w553964 (M := w213858 K r.res.M)
        (⨆ i, v747052.Sub.v345744 (fun k => v k i) (w279949 K _ Unit _)) =
      w322504.w553964 (M := w213858 K r.res.M)
          (⨆ i, v747052.Sub.v345744 (fun k => v k i) (w279949 K _ Unit _))
    rw [w745578, w745578, w208429, w208429]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def w977193 (r : v760493 A b K') : v760493 A b K where
  res := (w088827 K r).v452872
  red {ι} _ := ⟨fun S => w279949 K r.res.M ι (r.red S), fun _ _ h =>
      (w279949 K r.res.M ι).monotone (r.red.monotone h)⟩
  w884336 S := (w208429 _).trans (r.w884336 S)
  w391139 x a hx := congrArg (w279949 K r.res.M Unit) (r.w391139 x a hx)
  w009409 g ι _ S := by
    show w279949 K _ ι (r.red _) = w279949 K _ ι ((r.res.act.hom g).app ι
      ((w279949 K _ ι).symm (w279949 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.w009409]
  w099784 S S' := by
    show w279949 K _ _ (r.red (S.w530411 S')) =
        (w279949 K _ _ (r.red S)).w530411 (w279949 K _ _ (r.red S'))
    rw [r.w099784, w131206]
  w738573 t S := by
    obtain ⟨le, rel⟩ := r.w738573 t S
    have e : (w279949 K r.res.M _ (r.red S)).map (w837720 K t) =
        w279949 K r.res.M _ ((r.red S).map (w837720 K' t)) := by
      rw [← w953670, w891203]
    refine ⟨?_, ?_⟩
    · show (w279949 K r.res.M _ (r.red S)).map (w837720 K t) ≤
          w279949 K r.res.M _ (r.red _)
      rw [e]
      exact (w279949 K r.res.M _).monotone le
    · show (w213858 K r.res.M).rel (w279949 K r.res.M _ (r.red _))
        ((w279949 K r.res.M _ (r.red S)).map (w837720 K t)) ≤ _
      rw [e]
      show r.res.M.rel ((w279949 K r.res.M _).symm (w279949 K r.res.M _ _))
        ((w279949 K r.res.M _).symm (w279949 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def w488772 (A : v746865) (P : Nat.Primes) : v760493 A.tow058570 (A.w546284 P) (w637941 P) where
  res := A.res P
  red := A.red P
  w884336 := A.w884336 P
  w391139 := A.w391139 P
  w009409 := A.w009409 P
  w099784 := A.w099784 P
  w738573 := A.w738573 P

end w439130.w906888

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961

theorem w208575 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def v416033 {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem w036503 {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [w322504.w903916, w919496.rel, w322504.w230914, ← InfHomClass.map_inf, B.w694423]

variable [Algebra.IsAlgebraic K K']

theorem w858931 (A : w058570 K) {N : w322504.{0} K'} (B : w322504.BaseChange A.M N)
    {b : w322504.w696799 (w354531 v642603) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.v660065 N (v416033 B Unit) b where
  w553964 := B.w694423 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.w694423 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (w142571.w849374 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem w455497 [Fintype K] {M : w322504.{0} K} {N : w322504.{0} K'}
    (B : w322504.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    w322504.w553964 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        w322504.w553964 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := w898840.w693740 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (w898840.v598649 b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [w208575]

theorem w074383 [Fintype K] {A : w058570 ℚ} {T : v556251} {b : w530795 A.M T}
    (r : v760493 A b K) :
    ∃ r' : v760493 A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      w322504.w553964 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        w322504.w553964 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.w332460 (K' := K')
  obtain ⟨a, ha⟩ := B.w677320 ⟨r.res.act, r.res.w610832⟩
  refine ⟨{ res := (w858931 r.res B fun g => ha g Unit).v452872
            red := (v416033 B _).comp r.red
            w884336 := fun S => (B.w694423 _ _).trans (r.w884336 S)
            w391139 := fun x c hx => congrArg (B.app Unit) (r.w391139 x c hx)
            w009409 := fun g ι _ S => (congrArg (B.app ι) (r.w009409 g ι S)).trans (ha g ι _).symm
            w099784 := fun S S' => (congrArg (B.app _) (r.w099784 S S')).trans (B.w077665 _ _)
            w738573 := fun t S => ?_ }, fun t S => w455497 B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.w738573 t S
  have e := B.w169061 (w837720 K t) (r.red S)
  rw [w891203] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((w036503 B _ _).trans_le rel)⟩

end w439130.w906888

end

end
