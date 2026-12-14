module

public import P.M31590

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace w357961.w898840
open v747052
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def w910061 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => v724479 l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, w573080] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem w397238 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    v122109 K' x ∈ w910061 K' A := fun l => by simpa [v122109, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem w080008 (t : Matrix κ ι K) (x : ι → W) :
    v122109 K' (v089970 W t x) = v089970 (K' ⊗[K] W) (t.map (algebraMap K K')) (v122109 K' x) := by
  funext k
  simp [v122109, w830422, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem w845674 (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => v724479 l (v089970 _ (t.map (algebraMap K K')) z k)) = v089970 W t fun i => v724479 l (z i) := by
  funext k
  simp [w830422, map_sum, algebraMap_smul]

private theorem w360657 {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, v122109 K' (fun i => v724479 l (y i)) ∈ S) : y ∈ S := by
  refine w046748 (Module.Basis.singleton Unit K) fun π => ?_
  convert h (v489398 (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, v122109, w237499]

private theorem w420191 {M : v747052.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.v361912 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.v361912, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure w925072 {M : v747052.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  w005058 : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, w237499 b π y ∈ X.1

namespace w925072
section PP
variable {M : v747052.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem v171196 (h : w925072 b S X) (h' : w925072 b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := w521891 F K'
  exact ⟨fun hS x hx => w993116 b π hπ x ▸ h'.ret_mem _ (hS (h.w005058 x hx)) π,
    fun hX y hy => w046748 b fun π => h'.w005058 _ (hX (h.ret_mem y hy π))⟩

theorem v813901 (h : w925072 b S X) (h' : w925072 b S' X) : S = S' :=
  le_antisymm ((h.v171196 h').2 le_rfl) ((h'.v171196 h).2 le_rfl)

theorem v291865 (h : w925072 b S X) (h' : w925072 b S X') : X = X' :=
  le_antisymm ((h.v171196 h').1 le_rfl) ((h'.v171196 h).1 le_rfl)

theorem v906890 (b : Module.Basis n K F) : w925072 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, w192115],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, w577736]⟩

theorem v467638 (h : w925072 b S X) (h' : w925072 b S' X') : w925072 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.w005058 x hx.1, h'.w005058 x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem v479243 (h : w925072 b S X) (h' : w925072 b S' X') : w925072 b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact w538768 (K' := K') b a a' ▸ Submodule.add_mem_sup (h.w005058 a ha) (h'.w005058 a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact w350262 b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : w925072 b S X) (t : Matrix κ ι F) :
    w925072 b (S.map (v089970 _ (t.map (algebraMap F K')))) (X.map (w506487 b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact w679408 (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.w005058 x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact w198857 b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem v663963 (h : w925072 b T Y) (t : Matrix κ ι F) :
    w925072 b (T.comap (v089970 _ (t.map (algebraMap F K')))) (Y.v663963 (w506487 b t)) :=
  ⟨fun x hx => (w679408 (K' := K') b t x ▸ h.w005058 _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (w198857 b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem w910061 (b : Module.Basis n K F) (A : M.Sub ι) :
    w925072 b (w910061 K' A.1) (Sub.v361912 fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (w420191.1 hx m),
   fun y hy π => w420191.2 fun j => hy (v489398 b π j)⟩

theorem w352397 [DecidableEq ι] (h : w925072 b S X) :
    S = (w898840.w910061 K' X.1).map (v089970 _ ((w239487 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => w046748 b fun π => w878722 (K' := K') b
    (w237499 b π y) ▸ Submodule.mem_map_of_mem (w397238 (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine w046748 b fun π => ?_
  rw [w198857, w679408, w408289, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, w878722]
  exact S.smul_mem _ (h.w005058 _ (w420191.1 ((w925072.w910061 b X).ret_mem z hz π) l))
end PP

theorem up {M : w322504.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : w925072 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), w925072 c S Y ∧
      Fintype.card n * w322504.w553964 Y = Fintype.card m * w322504.w553964 X := by
  classical
  have hX := h.v291865 (h.w352397 ▸ (w925072.w910061 (K' := K') b X).map (w239487 b ι))
  refine ⟨(Sub.v361912 fun _ : m => X).map (w506487 c ((w239487 b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.w352397] using
      (w925072.w910061 (K' := K') c X).map ((w239487 b ι).map φ)
  · rw [w243546 φ b c (w239487 b ι) X, ← hX]
end w925072

section w708367
variable {M : v747052.{u} K}

theorem w519323 (A B : M.Sub ι) : w910061 K' (A ⊓ B).1 = w910061 K' A.1 ⊓ w910061 K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem w785714 : w910061 K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem w342484 : w910061 K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => w360657 fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, v122109]

theorem w447120 (A B : M.Sub ι) : w910061 K' (A ⊔ B).1 = w910061 K' A.1 ⊔ w910061 K' B.1 := by
  refine le_antisymm (fun y hy => w360657 fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show v122109 K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (w397238 ha) (w397238 ha')

theorem w013232 (t : Matrix κ ι K) (A : M.Sub ι) :
    w910061 K' (A.map t).1 = (w910061 K' A.1).map (v089970 _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => w360657 fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ w080008 (K' := K') t a ▸ Submodule.mem_map_of_mem (w397238 ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact w845674 l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem w008235 (t : Matrix κ ι K) (B : M.Sub κ) :
    w910061 K' (B.v663963 t).1 = (w910061 K' B.1).comap (v089970 _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [w845674]; rfl
end w708367

end w357961.w898840
