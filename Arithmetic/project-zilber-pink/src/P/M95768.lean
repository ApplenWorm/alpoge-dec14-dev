import P.M58596
import P.M57893
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)

variable {D : w063846} {y : w295602 D.n ℝ}

theorem w154488 (h : y ∈ D.X) {a : w295602 D.n ℚ} : a ∈ D.w481399 (D.v804134 y) ↔ w776185 D y a := by
  refine ⟨fun e => w796401.1 (w663332 e) y (w958473 h).2.2, fun e => w860166.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [v511422, b, c, w611040, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ w398963 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := w990276.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [w605519, ← w194913, show ad D.L ℝ y *ᵥ w729349 a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.v804134 y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [w605519, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem w874698 (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w599009 : F.w997614) : v206540 := by
  refine fun D => ⟨fun U t y x w109547 le ne hx p => lt_of_le_of_ne (sInf_le ⟨(w958473 w109547.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (w156905.2 le hx.2) (w958473 w109547.1.1).2.2
  · have c := w860166.1 ((w154488 hx.1).2 (p.2 _ p.1 (w567354 _)))
    have k : ∀ w ∈ w398963 U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (w295602 D.n ℝ)) :=
      w922871 fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((w485162 D U y).2 w109547).1 x hx).2 ⊥ (v286093.w536226 hx.1).2.1 fun w hw => ?_)
    have := w769347 hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (w924829 D _ y (w115923 (w958473 hy))).1
    exact ⟨N, _, w958473 hy, (w958473 hy).2.1, d⟩
  · have w109143 := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ w109143
    obtain ⟨c1, -, -, c2, -⟩ := w599009 D D _ U y is (w115923 a)
    rw [v286093.w555126] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, v286093.w035153 a.2.2⟩, ?_, v286093.w497516 w109143 d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.v804134 y ≤ U := sInf_le a.2
    have e : w398963 U ⊓ D.pp y = w398963 (D.v804134 y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (w156905.2 l))
      have := w359305 (L := D.L) (W := w398963 (D.v804134 y)) (fun z hz w hw => w663332 (b z hz w hw)) y a.2.2 _
        (w922871 (w115923 a).2.2 w hw.1)
      rw [w769347 hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, w457948, w457948, e]

theorem w772619 {κ : Type} {a b : κ → ℂ} (h : w478944 a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem w748634 (f1 : w230523.w459039) : w276988 := by
  classical
  intro D C k y ⟨hy, w331580, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.w499190 3, C.w180751 (RingEquiv.refl ℂ) x (v089970 γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have w391106 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.w180751 σ x x' v → w478944 (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, w331580, hζ, fun i j => w772619 ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (w772619 (w391106 σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have w271445 : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero w271445 hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ w271445]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, w560602⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (w772619 (w391106 σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => w560602 (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end w581521.w234091.w566471
