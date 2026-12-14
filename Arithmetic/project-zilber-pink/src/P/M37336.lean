import P.M58596
import P.M15518
import P.M88707
import P.M95035
import P.M06093

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w763171
open Matrix w581521.L
variable {D : w063846} {x y z : w295602 D.n ℝ} {U : w508236 D.n} {a : w295602 D.n ℚ}
theorem w933704 (d : D.w107538 U = U) : ∀ a ∈ w398963 U, ∀ z ∈ w398963 (D.w481399 U), v027078 D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((w934931 (W := LinearMap.ker (toBilin' (w825663 D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((w198395 _ _).trans (w630102 (fun x hx => ?_) a m))) c)
  have : D.w107538 U ≤ LinearMap.ker (toBilin' (w825663 D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← w519622, w860166.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem w922955 (a : w295602 D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [v511422, m, m', w611040, zero_mulVec, mulVec_zero, add_zero]
theorem w745107 (h : w776185 D y a) : y ∈ w398963 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := w990276.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, w605519, ← w194913, show ad D.L ℝ y *ᵥ w729349 a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem w641478 (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.w481399 U := w860166.2 fun x m => by
  rw [w605519, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem w744499 (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ v027078 D z z) : z = 0 := by_contra fun d => by
  have := w429658 h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem w070683 (h : w729349 a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem w013440 (h : y ∈ D.X) : D.w496948 ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
theorem w883369 : w792789 := fun D => by
  have w924829 := w442372 w764984 w926741 w172982 w337615
  have w485162 := w782889 w764984 w926741 w924829 (w819838 w764984 w926741 w172982)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => w796401.1 (w663332 k) y (w958473 h).2.2, fun k =>
    w641478 (sInf_le ⟨w922955 a, w745107 k⟩)⟩, fun _ => w744499 h, fun _ => w933704⟩⟩
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, w579066⟩ := (w485162 D ⊤ D.y₀).1 (w013440 w253539)
  have w : ∀ y ∈ D.X, y ∈ D.v460018 U D.y₀ := fun y m => w579066 ▸ ⟨m, w889875⟩
  obtain ⟨tt, w116464, -⟩ := (w485162 D U _).2 t0
  have w962180 : ∀ y V, D.w496948 V y → (∀ x ∈ D.X, x - y ∈ w398963 V) → D.pp y ≤ w398963 V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := w487949 w764984 w926741 w172982 v.1 Filter.univ_mem p
    exact (e _ (w383338 v.2.1) (w922871 v.2.2)).1 (k x a)
  have w821791 : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ w398963 U := fun y m v => w962180 y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have w349486 : ∀ y ∈ D.X, y ∈ w398963 U := fun y m => by
    obtain ⟨a, ha, c⟩ := (w924829 D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := w307637 fun u v => by
      rw [← mulVec_mulVec, w605519, w796401.1 c _ (w821791 y m v), neg_zero, zero_mulVec]
    have e := w567354 (L := D.L) (y - a)
    rw [w550753, sub_mulVec, w796401.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (w744499 m e (by
      rw [v027078, sub_dotProduct, show a ⬝ᵥ _ = 0 from w933704 w116464 a ha _ c, w198395, w891079, z, trace_zero, sub_zero]))]
  have w441057 : ∀ a, a ∈ D.w481399 U ↔ ∀ x ∈ D.X, w776185 D x a := fun a => ⟨fun k x m => w796401.1 (w663332 k) x (w349486 x m), fun k =>
    w641478 (t0.2 _ (w922955 a) (inf_le_right.trans (w962180 _ _ (w115923 ⟨w253539, w922955 a, w745107 (k _ w253539)⟩) fun x b =>
      sub_mem (w745107 (k x b)) (w745107 (k _ w253539)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => w070683 (w585499 t0.1 _ (w663332 m) fun x b =>
    (w198395 _ _).trans (w933704 w116464 x b _ (w663332 k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, w441057, fun y m =>
      ⟨tt y (w y m), w349486 y m, fun V v => ((w485162 D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := w582146 (L := D.L) U (fun w a k => w070683 (w585499 t0.1 _ (w663332 a) (w630102 k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (w441057 _).2 fun x a => w585499 (w013440 a) _ w889875 fun v _ => ?_, add_sub_cancel _ _⟩
  rw [w519622, w630102 k _ (w821791 x a v), neg_zero]

end w581521.w234091.w763171
