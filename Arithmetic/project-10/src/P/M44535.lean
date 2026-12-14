module

public import P.M31590

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace w357961.w898840
open v747052
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def w910061 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => v724479 l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, w573080] using hy _

omit [Fintype ι] in
theorem w397238 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    v122109 K' x ∈ w910061 K' A := fun l => by simp only [v122109, w022661]; exact A.smul_mem (l 1) hx

structure w925072 {M : v747052.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  w005058 : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, w237499 b π y ∈ X.1

namespace w925072
section PP
variable {M : v747052.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem v171196 (h : w925072 b S X) (h' : w925072 b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => w046748 b fun π => h'.w005058 _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := w521891 F K'
  rw [← w993116 b π hπ x]
  exact h'.ret_mem _ (l (h.w005058 x hx)) π

theorem v813901 (h : w925072 b S X) (h' : w925072 b S' X) : S = S' :=
  le_antisymm ((h.v171196 h').2 le_rfl) ((h'.v171196 h).2 le_rfl)

theorem v291865 (h : w925072 b S X) (h' : w925072 b S X') : X = X' :=
  le_antisymm ((h.v171196 h').1 le_rfl) ((h'.v171196 h).1 le_rfl)

theorem v906890 (b : Module.Basis n K F) : w925072 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.v860310.1 hx, w192115]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, w577736]; exact zero_mem _⟩

theorem v467638 (h : w925072 b S X) (h' : w925072 b S' X') : w925072 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.w005058 x hx.1, h'.w005058 x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem v479243 (h : w925072 b S X) (h' : w925072 b S' X') : w925072 b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.v041526.1 hx
    rw [w538768]
    exact Submodule.add_mem_sup (h.w005058 a ha) (h'.w005058 a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [w350262]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : w925072 b S X) (t : Matrix κ ι F) :
    w925072 b (S.map (v089970 _ (t.map (algebraMap F K')))) (X.map (w506487 b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.w005058 x hx, (w679408 b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (w198857 b π t y).symm⟩

theorem v663963 (h : w925072 b T Y) (t : Matrix κ ι F) :
    w925072 b (T.comap (v089970 _ (t.map (algebraMap F K')))) (Y.v663963 (w506487 b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← w679408]; exact h.w005058 _ hx,
    fun y hy π => by rw [Sub.v205885, ← w198857]; exact h.ret_mem _ hy π⟩

theorem w910061 (b : Module.Basis n K F) (A : M.Sub ι) : w925072 b (w910061 K' A.1) (Sub.v361912 fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.v089462.2 fun l => hy (v489398 b π l)⟩
  rw [w408289]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (w397238 (Sub.v089462.1 hx l))

theorem w352397 [DecidableEq ι] (h : w925072 b S X) :
    S = (w898840.w910061 K' X.1).map (v089970 _ ((w239487 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => w046748 b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, w397238 (h.ret_mem y hy π), w878722 b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => w046748 b fun π => ?_
    rw [w408289]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, w878722]
    exact h.w005058 _ (hy (v489398 b π l))
end PP

theorem up {M : w322504.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : w925072 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), w925072 c S Y ∧ Fintype.card n * w322504.w553964 Y = Fintype.card m * w322504.w553964 X := by
  classical
  have hX : (Sub.v361912 fun _ : n => X).map (w506487 b (w239487 b ι)) = X :=
    ((w910061 b X).map (w239487 b ι)).v291865 (by rwa [← h.w352397])
  have e : ((w239487 b ι).map φ).map (algebraMap E K') = (w239487 b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (w910061 (K' := K') c X).map ((w239487 b ι).map φ)
  rw [e, ← h.w352397] at hY
  exact ⟨_, hY, by rw [w243546 φ b c, hX]⟩
end w925072

section w708367
variable {M : v747052.{u} K}

theorem w519323 (A B : M.Sub ι) : w910061 K' (A ⊓ B).1 = w910061 K' A.1 ⊓ w910061 K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem w785714 : w910061 K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem w342484 : w910061 K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := w925072.w910061 (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.w843876] at h
  exact h.v813901 (.v906890 _)

theorem w447120 (A B : M.Sub ι) : w910061 K' (A ⊔ B).1 = w910061 K' A.1 ⊔ w910061 K' B.1 := by
  have h := w925072.w910061 (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.w875400] at h
  exact h.v813901 ((w925072.w910061 _ A).v479243 (.w910061 _ B))

theorem w013232 (t : Matrix κ ι K) (A : M.Sub ι) :
    w910061 K' (A.map t).1 = (w910061 K' A.1).map (v089970 _ (t.map (algebraMap K K'))) := by
  have h := (w925072.w910061 (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [w097704, w069134] at h
  exact (w925072.w910061 _ _).v813901 h

theorem w008235 (t : Matrix κ ι K) (B : M.Sub κ) :
    w910061 K' (B.v663963 t).1 = (w910061 K' B.1).comap (v089970 _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [w830422]
end w708367

end w357961.w898840
