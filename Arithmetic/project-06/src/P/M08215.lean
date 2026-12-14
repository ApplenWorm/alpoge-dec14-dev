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
  ⟨w603950 v fun _ => (pure _).1, w337399 v fun _ => (pure _).2.1.trans (v747052.Sub.w972527 _).le⟩

omit pure in
theorem w817769 (d : v528738 A ι) : d.eval V = ((v814383 d.v fun i => V (d.a i)) ⊓ v663963 d.k ⊥).map d.p := by
  rw [v528738.eval, w758223, w758223, w758223]

theorem v132512 (d : v528738 A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := w119062 pure d.v d.a
  rw [w817769]
  exact ⟨T.w944867 _ _ (T.w088030 _ _ h.1 _ (T.bot_mem' _)), w112036 _ (inf_le_left.trans h.2)⟩

theorem w939606 (d : v528738 A ι) : T.v857391 (T.v609327 (d.eval V)) =
    T.v857391 (T.v609327 (v814383 (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.v857391 (T.v609327 (v814383 (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := w119062 pure d.v d.a
  have h₁ := w539922 d.k hX ho
  have h₂ := w539922 (fromRows d.k d.p) hX ho
  have h₃ := w539922 d.p (T.w088030 d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← w217642] at h₃
  rw [← v042817, ← v042817, w817769]
  linarith

def w024436 (d : v528738 A ι) : w459909 T ι := w511837 (d.eval V) (v132512 pure d).1 (v132512 pure d).2

theorem w459320 (a : A) : (w024436 pure (v528738.gen a)).1 = V a := by
  change T.v609327 _ = _
  rw [v528738.w241943, w722763 (pure a)]

theorem w180084 (d d' : v528738 A ι) : w024436 pure (d.v467638 d') = w024436 pure d ⊓ w024436 pure d' := by
  refine Subtype.ext ?_
  change T.v609327 _ = T.v609327 _ ⊓ T.v609327 _
  rw [v528738.w148012, w759215 (v132512 pure d).1 (v132512 pure d).2 (v132512 pure d').1 (v132512 pure d').2]

theorem w767125 (t : Matrix κ ι ℤ) (d : v528738 A ι) : w024436 pure (d.map t) = w536733 t (w024436 pure d) := by
  refine Subtype.ext ?_
  change T.v609327 _ = T.v609327 (Sub.map t (T.v609327 _))
  rw [v528738.v803917, w758223, w226692 t (v132512 pure d).1 (v132512 pure d).2]
end

theorem w446086 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    w919496.v560712 (S.map t : M.Sub κ) (S'.map t) ≤ w919496.v560712 S S' :=
  (le_add_of_nonneg_right (w919496.w678893 _ _)).trans (w322504.w751202 t S S')

theorem w608276 (gen : ∀ (ι : Type) [Fintype ι], M.w056596 (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.v229830 (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.v857391 (T.v609327 (v814383 v fun i => V (a i))) = w322504.w553964 (w104239 v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → w459909 T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.v857391 (f ι S).1 = w322504.w553964 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (w837720 ℚ t)) = w536733 t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → w459909 T ι → Prop := fun ι _ S X =>
    ∃ d : v528738 A ι, d.eval U = S ∧ w024436 pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.v857391 (T.v609327 (d.eval V)) = w322504.w553964 (M := M) (d.eval U)
    rw [w939606 pure, v528738.w172082, rk, rk, w828466, w828466]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.v467638 d', v528738.w148012 U d d', w180084 pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ w919496.v510590 {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, w305471⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := v528738.w489192 top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, w305471⟩
  choose f ext w725699 w326219 using fun (ι : Type) [Fintype ι] => w919496.v230108 (val_eq ι) (inf ι) (dense ι)
  have w994276 : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), w919496.v560712 (f ι S) (f ι S') ≤ w919496.v560712 S S' := fun ι _ =>
    w919496.w446086 (Monotone.of_map_inf (w326219 ι)) (w725699 ι)
  refine ⟨f, fun a => ?_, w725699, w326219, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨v528738.gen a, v528738.w241943 U a, rfl⟩, w459320]
  · refine w919496.w456796 (dense ι) (fun _ _ => (w994276 κ _ _).trans (w446086 ..))
      (fun _ _ => (w891981 ..).trans (w994276 ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, v528738.v803917 U t d, rfl⟩, w767125]

end w790957
end w357961
