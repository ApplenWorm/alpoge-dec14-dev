module
public import P.M35134
public import P.M33814
public import P.M09732

@[expose] public section

noncomputable section
namespace w357961
namespace w790957
open v747052 v747052.Sub Matrix v556251

variable {M : w322504.{0} ℚ} {T : v556251} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.v229830 (V a))
include pure

theorem w119062 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (v814383 v fun i => V (a i)) ∈ T.C ρ ∧ (v814383 v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.w944867 _ _ (pure (a i)).1, w337399 v fun i => (pure (a i)).2.1.trans_eq (v556251.w972527 _)⟩

omit pure in
theorem w817769 (d : v528738 A ι) : d.eval V = ((v814383 d.v fun i => V (d.a i)) ⊓ v663963 d.k ⊥).map d.p := by
  simp only [v528738.eval, w758223]

theorem v132512 (d : v528738 A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := w119062 pure d.v d.a
  exact w817769 d ▸ ⟨T.w944867 _ _ (T.w088030 _ _ hC _ (T.bot_mem' _)),
    w112036 _ (inf_le_left.trans ho)⟩

theorem w939606 (d : v528738 A ι) : T.v857391 (T.v609327 (d.eval V)) =
    T.v857391 (T.v609327 (v814383 (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.v857391 (T.v609327 (v814383 (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := w119062 pure d.v d.a
  have h₁ := w539922 (fromRows d.k d.p) hC ho
  have h₂ := w539922 d.k hC ho
  simp only [v042817, w217642, ← inf_assoc] at h₁ h₂
  rw [w817769]
  linarith [w539922 d.p (T.w088030 d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def w024436 (d : v528738 A ι) : w459909 T ι := w511837 (d.eval V) (v132512 pure d).1 (v132512 pure d).2

theorem w459320 (a : A) : (w024436 pure (v528738.gen a)).1 = V a :=
  (congrArg T.v609327 (v528738.w241943 V a)).trans (w722763 (pure a))

theorem w180084 (d d' : v528738 A ι) : w024436 pure (d.v467638 d') = w024436 pure d ⊓ w024436 pure d' :=
  Subtype.ext <| (congrArg T.v609327 (v528738.w148012 V d d')).trans <|
    w759215 (v132512 pure d).1 (v132512 pure d).2 (v132512 pure d').1 (v132512 pure d').2

theorem w767125 (t : Matrix κ ι ℤ) (d : v528738 A ι) : w024436 pure (d.map t) = w536733 t (w024436 pure d) := by
  refine Subtype.ext ((congrArg T.v609327 ((v528738.v803917 V t d).trans ?_)).trans
    (w226692 t (v132512 pure d).1 (v132512 pure d).2).symm)
  rw [w758223]
end

theorem w446086 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    w919496.v560712 (S.map t : M.Sub κ) (S'.map t) ≤ w919496.v560712 S S' :=
  w919496.w773081 (fun _ _ => v747052.Sub.v146988 t)
    (fun X Y h => by
      show w322504.w553964 _ - w322504.w553964 _ ≤ w322504.w553964 _ - w322504.w553964 _
      linarith [w322504.w361357 t X, w322504.w361357 t Y, w322504.w168669 (inf_le_inf_right (v663963 t (⊥ : M.Sub κ)) h)]) S S'

private theorem w130815 {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    w104239 v W = v814383 (w837720 ℚ v) W := by rw [w322504.w497050]; rfl

theorem w608276 (gen : ∀ (ι : Type) [Fintype ι], M.w056596 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.v229830 (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.v857391 (T.v609327 (v814383 v fun i => V (a i))) = w322504.w553964 (w104239 v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → w459909 T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.v857391 (f ι S).1 = w322504.w553964 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (w837720 ℚ t)) = w536733 t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ w919496.v510590 {S | ∃ d : v528738 A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, w305471⟩ => ⟨v528738.w489192 top hB, w305471⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → w459909 T ι, (∀ d : v528738 A ι, f (d.eval U) = w024436 pure d) ∧
      (∀ S, w919496.val (f S) = w919496.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := w919496.v230108 (L := M.Sub ι) (L' := w459909 T ι)
      (P := fun S X => ∃ d : v528738 A ι, d.eval U = S ∧ w024436 pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.v857391 (T.v609327 _) = w322504.w553964 _
        rw [w939606 pure, v528738.w172082 U d, rk, rk, w130815, w130815])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.v467638 d', v528738.w148012 U d d', w180084 pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, w305471⟩ => ⟨B, ⟨_, d, hd, rfl⟩, w305471⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      w919496.v560712 ((key ι).choose S) ((key ι).choose S') = w919496.v560712 S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [w919496.w080976, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => w919496.w456796 (dense ι)
      (fun X Y => (iso κ _ _).trans_le (w446086 _ X Y)) (fun X Y => (w891981 t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← v528738.w241943 U a, (key Unit).choose_spec.1, w459320]
  · rintro _ ⟨d, rfl⟩
    rw [← v528738.v803917, (key κ).choose_spec.1, (key ι).choose_spec.1, w767125]

end w790957
end w357961
