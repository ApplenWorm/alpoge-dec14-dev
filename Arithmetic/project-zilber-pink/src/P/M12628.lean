module
public import P.M21712
public import P.M09732
import P.M08215

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
open v747052.Sub v556251 w790957
universe u

structure w530795 (M : w322504.{0} ℚ) (T : v556251) where
  w199037 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.v229830 (w199037 S) ∧ T.v857391 (w199037 S) = w322504.w553964 S
  w530411 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    w199037 (S.w530411 S' : M.Sub (ι ⊕ κ)) = (w199037 S).w530411 (w199037 S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    w199037 (S ⊓ S'.v663963 (w837720 ℚ t)) = w199037 S ⊓ (w199037 S').v663963 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (w199037 S).map t ≤ w199037 (S.map (w837720 ℚ t))

private theorem w395156 {ι κ : Type} [Fintype ι] [Fintype κ] {M : w322504.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.v663963 (c • t) = B.v663963 t :=
  ⟨Subtype.ext (by simp [w064716, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [w064716, Submodule.comap_smul, hc.ne_zero])⟩

theorem w195259 (M : w322504.{0} ℚ) (hm : M.v296260 = 1) (T : v556251) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.w056596 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.v229830 (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.v857391 (T.v609327 (v747052.Sub.v814383 v fun i => V (a i))) = w322504.w553964 (w104239 v fun i => U (a i))) :
    ∃ b : w530795 M T, ∀ a, b.w199037 (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, w428092⟩ := w608276 gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.v609327 ((f ι S).1.map t) = (f κ (S.map (w837720 ℚ t))).1 := fun t S => by rw [w428092]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (w837720 ℚ t))).1 := fun t S => hs t S ▸
    (w253585 (T.w944867 t _ (f _ S).2.1) (w112036 t (f _ S).2.2.1)).2.1
  have w308141 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (w837720 ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.v663963 t := fun t S S' h =>
    w122697.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.w530411 (f _ S').2
    show (f _ _).1 = ((f _ S).1).w530411 (f _ S').1
    refine v229830.v561332 (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, w322504.w008455])
    rw [w747032 (f _ S).1]
    refine le_inf (w308141 _ _ _ ?_) (w308141 _ _ _ ?_) <;> rw [w361061, w122697, w747032]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).v663963 t
    refine v229830.v561332 (f _ _).2 (hX.w088030 t hY) (le_inf (mono inf_le_left) (w308141 _ _ _
        (w122697.2 inf_le_right))) ?_
    have e1 := w789067 (hX.w088030 t hY) t
    rw [inf_assoc, ← v747052.Sub.v584414, inf_bot_eq, w394889, w759215 (T.w944867 t _ hX.1)
        (w112036 t hX.2.1) hY.1 hY.2.1,
      w722763 hY, hs, ← hi, hrk] at e1
    have e2 := w789067 hX t
    rw [hs, hrk, hrk] at e2
    have m1 := w322504.w361357 (w837720 ℚ t) (S ⊓ S'.v663963 (w837720 ℚ t))
    rw [w394889, inf_assoc, ← v747052.Sub.v584414, inf_bot_eq] at m1
    have w066881 := w322504.w361357 (w837720 ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace w530795
variable {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w557385 (hm : M.v296260 = 1) : b.w199037 (⊤ : M.Sub ι) = T.o.pow ι :=
  v229830.v561332 (b.pure ⊤).1 w891229.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, w322504.w038050, hm,
      mul_one, w891229.2])
theorem w422231 : b.w199037 (⊥ : M.Sub ι) = ⊥ :=
  (v229830.v561332 w762388.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, w322504.w629957,
      w762388.2])).symm
theorem w569206 (S S' : M.Sub ι) : b.w199037 (S ⊓ S') = b.w199037 S ⊓ b.w199037 S' := by
  classical
  simpa [w672750] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem w368118 (S S' : M.Sub ι) : b.w199037 (S ⊔ S') = T.v609327 (b.w199037 S ⊔ b.w199037 S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := w679105 hX.1 hX.2.1 hY.1 hY.2.1
  rw [w722763 hX, w722763 hY, w722763 (hX.v467638 hY), ← b.w569206, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (v229830.v561332 (w253585 hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (w309285 hC (b.pure _).1 (sup_le (b.w199037.mono le_sup_left) (b.w199037.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [w322504.w863387 S S']
theorem w980270 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.w199037 S) (T.w247121 φ (b.w199037 S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.w980270 (b.pure S').1 hφ
  rw [← b.w569206, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [w322504.w903916, ← ENNReal.ofReal_mul hφ]; rfl
private theorem w536965 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.w199037 (S.map (w837720 ℚ t)) = T.v609327 ((b.w199037 S).map t) := by
  have hX := (b.pure S).1
  have hC := T.w944867 t _ hX.1
  refine (v229830.v561332 (w253585 hC (w112036 t hX.2.1)).1 (b.pure _).1 (w309285 hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := w789067 hX t
  have k := b.comap t S ⊥
  rw [b.w422231] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := w322504.w361357 (w837720 ℚ t) S
  rw [(b.pure _).2]; linarith

section w696799
variable {Γ : Type} [Group Γ] (a : v747052.w696799 Γ M.tov747052) (a' : T.w696799 Γ) (g : Γ)
private theorem w847684 (hm : M.v296260 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.w199037 U) = b.w199037 ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : v747052.v968609 𝒰 ι S) :
    a'.app g (b.w199037 S) = b.w199037 ((a.hom g).app ι S) := by
  have w684084 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.w199037 (X.v663963 (w837720 ℚ t)) = T.o.pow ι ⊓ (b.w199037 X).v663963 t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.w557385 hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.w422231, a'.v906890, v747052.Hom.w696044, b.w422231]
  | @inf ι _ A B _ _ w615803 w941401 =>
    rw [b.w569206, a'.v467638 g (b.pure A).1.1 (b.pure B).1.1, w615803, w941401, v747052.Hom.w102243, b.w569206]
  | @sup ι _ A B _ _ w615803 w941401 =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.w368118, a'.v609327 g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, w615803, w941401,
      v747052.Hom.w107827, b.w368118]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := w782199 t
    have hX := (b.pure A).1
    rw [(a.hom g).w169061, (w395156 hc _ _ ⊥).1, (w395156 hc _ _ ⊥).1, b.w536965, b.w536965,
      a'.v609327 g (T.w944867 _ _ hX.1) (w112036 _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := w782199 t
    rw [(a.hom g).w884161, (w395156 hc _ ⊥ _).2, (w395156 hc _ ⊥ _).2, w684084, w684084,
      a'.w088030 g _ _ w909028 _ (b.pure B).1.1, a'.o, ih]
end w696799

theorem w774904 (hm : M.v296260 = 1) {Γ : Type} [Group Γ] (a : v747052.w696799 Γ M.tov747052)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((a.hom g).app ι S) = w322504.w553964 S) (a' : T.w696799 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.w056596 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.w199037 U) = b.w199037 ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.w199037 S) = b.w199037 ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.w247121 φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, v747052.v968609 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, w570789⟩ e S
    refine w733473 (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, w522544, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.w056596 𝒰 ι) δ w522544
    have w : T.rel (T.w247121 φ (G B)) (T.w247121 φ (G S)) ≤ T.rel (G B) (T.w247121 φ (G S)) := by
      simpa [v556251.w247121, sup_assoc] using w924590.w650781 _ (G B) (T.w247121 φ (G S)) (T.w857491 φ
          (T.o.pow ι))
    calc T.rel (F S) (T.w247121 φ (G S)) ≤ T.rel (F S) (T.w247121 φ (G B)) + T.rel (T.w247121 φ (G B)) (T.w247121 φ
        (G S)) :=
          w924590.w668624 _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (w570789 B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, w322504.w903916, w322504.w903916, ← ENNReal.ofReal_add
            (w919496.w858848 _ _) (w919496.w858848 _ _), ← w919496.w189959,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have w567507 : P fun S => a'.app g (b.w199037 S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.w647272 φ _ w909028)
    rw [v556251.w247121, ← a'.w103770 g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.w647272 _ _ w909028), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.w980270 S S' (Nat.cast_nonneg φ)⟩
  have w076372 : P fun S => b.w199037 ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.w980270 _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [w322504.w289513.rel (ha g)])⟩
  have e := fun B (hB : v747052.v968609 𝒰 ι B) => w847684 b a a' g hm (h g) hB
  exact le_antisymm (key _ _ w567507 w076372 e S) (key _ _ w076372 w567507 (fun B hB => (e B hB).symm) S)
end w530795

end w357961
