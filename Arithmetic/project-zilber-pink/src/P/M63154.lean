module

public import P.M64373

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w883257
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y']
  [Module R Y'] [AddCommGroup Q'] [Module R Q']

def v834982 (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem w015933 (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    v834982 j q S ≤ v834982 j q T ↔ S ≤ T :=
  (Submodule.map_le_map_iff_of_injective hj _ _).trans
    (Submodule.comap_le_comap_iff_of_surjective hq)

theorem w754683 (hj : Function.Injective j) (S T : Submodule R Q) :
    v834982 j q (S ⊓ T) = v834982 j q S ⊓ v834982 j q T := by
  simp only [v834982, Submodule.comap_inf]
  exact Submodule.map_inf _ hj

theorem w301103 (Z : Submodule R X) : v834982 j q (Z.map q) = Z.map j ⊔ v834982 j q ⊥ := by
  simp only [v834982, Submodule.comap_map_eq, Submodule.map_sup, Submodule.comap_bot]

theorem w819697 (hq : Function.Surjective q) (S T : Submodule R Q) :
    v834982 j q (S ⊔ T) = v834982 j q S ⊔ v834982 j q T := by
  rw [← Submodule.map_sup_comap_of_surjective hq S T, w301103, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem w502137 (Z : Submodule R Y) :
    v834982 j q ((Z.comap j).map q) = Z ⊓ v834982 j q ⊤ ⊔ v834982 j q ⊥ := by
  rw [w301103, Submodule.map_comap_eq, inf_comm]
  simp only [v834982, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem w277115 (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : v834982 j' q' (S.map a) = (v834982 j q S).map c ⊔ v834982 j' q' ⊥ := by
  have hS : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hq]
  rw [hS, w301103, ← Submodule.map_comp, ← hcb, Submodule.map_comp]
  rfl

theorem w278433 (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b)
    (hcb : c ∘ₗ j = j' ∘ₗ b) (S : Submodule R Q') :
    v834982 j q (S.comap a) = (v834982 j' q' S).comap c ⊓ v834982 j q ⊤ := by
  ext y
  simp only [v834982, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    exact ⟨⟨b x, by rw [← h1]; exact hx, h2.symm⟩, x, rfl⟩
  · rintro ⟨⟨z, hz, w100591⟩, x, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    obtain rfl : z = b x := hj' (w100591.trans h2)
    exact ⟨x, by rw [h1]; exact hz, rfl⟩
end Over

section w775258
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def w562871 (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w900299 (A : Submodule R (κ → W)) : Function.Injective (w562871 A ι) :=
  fun _ _ h => funext fun i => Subtype.ext (funext fun k => congrFun h (i, k))

theorem w897834 {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] {q : X →ₗ[R] Q} (hq : Function.Surjective q) :
    Function.Surjective (q.compLeft ι) :=
  fun g => ⟨fun i => (hq (g i)).choose, funext fun i => (hq (g i)).choose_spec⟩

theorem w982592 [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] (q : X →ₗ[R] Q) (t : Matrix ι' ι R) :
    v089970 Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ v089970 X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  show ∑ i, t k i • q (x i) = q (∑ i, t k i • x i)
  simp [map_sum]

open Classical in
theorem w081676 [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    v089970 W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ w562871 A ι =
      w562871 A ι' ∘ₗ v089970 A t := by
  refine LinearMap.ext fun y => funext fun p => ?_
  obtain ⟨i', k⟩ := p
  simp [w830422, w562871, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_apply]

theorem w121207 [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => v089970 (∀ i, V i) t x k i) = v089970 (V i) t fun k => x k i := by
  funext k
  simp [w830422, Finset.sum_apply]
end w775258

end w357961.w883257
