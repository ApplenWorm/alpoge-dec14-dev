import P.M15673
import P.M24189

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w581521.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : w063846} {U V : w508236 D.n} {y y' : w295602 D.n ℝ} {γ : w473129 D.n}
theorem w863841 (h : D.w496948 U y) : ∀ a ∈ D.v804134 y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : w508236 D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [w512220, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [w611040, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [w758509, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.v804134 y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ w398963 N from ⟨fun a u b v x w => ?_, w990276.2 fun φ x w => ?_⟩)
  · rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← w194913]; exact w990276.1 (h.2.2 x w) φ
theorem w555126 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w343542 (w430843 γ) *ᵥ y = v089970 γ y := by
  have : w343542 (w430843 γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [w343542, w430843]
  rw [this]; rfl
theorem w965465 (h : U ≤ V) : D.v460018 U y ⊆ D.v460018 V y := fun _ a => ⟨a.1, w156905.2 h a.2⟩
variable (x : w037870)
include x
theorem w975437 (h : D.w496948 U y) (h' : D.w496948 V y) (s : D.v460018 U y ⊆ D.v460018 V y) : D.w457948 U y ≤ D.w457948 (U ⊓ V) y :=
  ((x.w497427 D U y h).2.1 _ (w733777 h h') fun _ a => ⟨a.1, by rw [w442435]; exact ⟨a.2, (s a).2⟩⟩).1
theorem w321958 (h : D.w496948 U y) (h' : D.w496948 V y) (s : D.w457948 U y ≤ D.w457948 (U ⊓ V) y) : D.v460018 U y ⊆ D.v460018 V y :=
  (((x.w497427 D _ y (w733777 h h')).2.1 U h (w965465 inf_le_left)).2 s).ge.trans (w965465 inf_le_right)
omit x in
theorem w948242 (h : D.w496948 U y) (h' : D.w496948 V y) (s : D.w457948 U y ≤ D.w457948 (U ⊓ V) y) : w398963 U ⊓ D.pp y ≤ w398963 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 inf_le_left))
    (by rw [w396689 h, w396689 (w733777 h h')]; omega)).ge.trans (inf_le_left.trans (w156905.2 inf_le_right))
theorem w230670 (g : w581521.w323984 D.L D.y₀ γ) (h : D.w496948 U y) : D.w496948 (U.map (w430843 γ).mulVecLin) (v089970 γ y) ∧
    v089970 γ '' D.v460018 U y = D.v460018 (U.map (w430843 γ).mulVecLin) (v089970 γ y) ∧ D.w457948 (U.map (w430843 γ).mulVecLin) (v089970 γ y) = D.w457948 U y ∧
    D.v804134 (v089970 γ y) = (D.v804134 y).map (w430843 γ).mulVecLin ∧ (D.v970510 U y → D.v970510 (U.map (w430843 γ).mulVecLin) (v089970 γ y)) := by
  have := x.w599009 D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (w343542 (w430843 γ)).mulVec = v089970 γ from funext (w555126 γ)] at this
theorem w401811 (g : w581521.w323984 D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (v089970 γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := w230670 x g (w115923 (w958473 h))
  rw [w063846.sd, b, a]; rfl
omit x in
theorem v924111 (γ : w473129 D.n) (U : w508236 D.n) : (U.map (w430843 γ).mulVecLin).map (w430843 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem w169371 (w314679 : w399875.w191386) (g : γ ∈ D.w499190 3) (h : D.w496948 U y) {n : ℕ} (d : D.v699124 U n) : D.v699124 (U.map (w430843 γ).mulVecLin) n := by
  obtain ⟨v, w573381⟩ := ((x.w924829 D U y h).2.1 n).1 d
  exact ((x.w924829 D _ _ (w230670 x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((w314679 D).choose_spec U y n v h w573381).2.2 γ g⟩
theorem w856044 (w314679 : w399875.w191386) (g : γ ∈ D.w499190 3) {c : ℝ} (h : H.v721114 D y c) : H.v721114 D (v089970 γ y) c := by
  obtain ⟨U, X, a1, a2, a3, w560602, w531508⟩ := h
  obtain ⟨-, -, -, w747348, w583709⟩ := w230670 x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← v924111 γ U, e, Submodule.map_bot]), w583709 a2, w747348 ▸ Submodule.map_mono a3, w169371 x w314679 g a2.1 w560602, w531508⟩
theorem w791464 (w314679 : w399875.w191386) (D : w063846) (N : ℕ) : ∃ N', ∀ (U V : w508236 D.n) y, D.w496948 U y → D.w496948 V y → D.w496948 (U ⊔ V) y →
    (∃ n ≤ N, D.v699124 U n) → (∃ n ≤ N, D.v699124 V n) → ∃ n ≤ N', D.v699124 (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.v699124 (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, w570428⟩ ⟨m, m1, w066881⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (w230670 x g' s).1
  have e := (x.w924829 D _ _ s').1
  have d := w169371 x w314679 (inv_mem g) s' e.choose_spec
  rw [v924111] at d
  refine ⟨_, hN ⟨(U.map (w430843 γ).mulVecLin, V.map (w430843 γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨w169371 x w314679 g a w570428, _, r, (w230670 x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨w169371 x w314679 g b w066881, _, r, (w230670 x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem w827593 (w314679 : w399875.w191386) (w883369 : w234091.w792789) (D : w063846) (N c : ℕ) : ∃ N', ∀ (U : w508236 D.n) y y' t, D.w496948 U y →
    D.v460018 U y ⊆ D.v460018 (D.v804134 y) y → y' ∈ D.v460018 U y → w234091.w290982 D U t y' → (∃ n ≤ N, D.v699124 U n) → H.v721114 D y' c →
      ∃ V, D.w496948 V y ∧ D.v460018 V y ⊆ D.v460018 (D.v804134 y) y ∧ D.w457948 U y < D.w457948 V y ∧ ∃ n ≤ N', D.v699124 V n := by
  obtain ⟨N', hN⟩ := w791464 x w314679 D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, w570428⟩ ⟨V, m, v0, v1, v2, v3, w490815⟩ => ?_⟩
  have h' := w021238 h w
  have nm := w115923 (w958473 h.1)
  have am := ((x.w811016 D _ y).1 (w958473 h.1)).1 y' (s w)
  have w951490 : V ≤ D.v804134 y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.w496948 (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, w747348, b', w583709, rfl⟩ := Submodule.mem_sup.1 hb
      rw [w512220, add_mulVec, mulVec_add, mulVec_add, w605519 a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b w747348) (neg_mem (w863841 h' b' (v2 w583709) a a1))))
        (add_mem (Submodule.mem_sup_left (w863841 h' a' (v2 a2) b w747348)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' w583709)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [w969224, mulVec_add, w384980]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.w496948 (U ⊔ V) y := w021238 k ⟨h.1, w156905.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', w555327 x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, w570428⟩ ⟨m, le_max_of_le_right (by exact_mod_cast w490815), v3⟩⟩
  · obtain ⟨a, a1, b, w747348, rfl⟩ := Submodule.mem_sup.1 (w384980.le hz.1)
    rw [← neg_mem_iff, ← w769347 h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (w948242 h nm (w975437 x h nm s) ⟨w922871 h.2.2 _ (w922871 h.2.2 a a1), _, rfl⟩)
      (w922871 nm.2.2 _ (w922871 nm.2.2 b (w156905.2 w951490 w747348)))
  · have e := ((x.w497427 D U y' h').2.1 _ k (w965465 le_sup_left)).2 (((w098722 k' w.1).trans le).trans (w098722 h' h.1))
    have w654060 := ((x.w485162 D V y').2 v1).2.2 U y' h' ((w965465 le_sup_right).trans e.ge)
    have w525304 := w860166.1 ((((w883369 D).2 y' w.1).1 _).2 (p.2 _ p.1 (w567354 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := w922871 (W := ⊥) (fun a ha => p.2 a (w654060 ha) (w525304 a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← w769347 w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open w228282 w810138
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : w300491 (g + r)} (a : w481439)
theorem w182339 (l : w326116) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, w155687 A) : 𝔩 ≤ (v482476 g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.w057649 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, w747348, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', w583709, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) w583709, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 w747348 (by simp [w238469])).trans (by simp [w601501])⟩
theorem w666415 (h : 𝔩 ≤ 𝔨) (T : w300491 (g + r)) : w481299 𝔩 T ≤ w481299 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem w856841 (h : w228282.w496948 𝔩 T) (h' : w228282.w496948 𝔨 T) : w228282.v460018 𝔩 T ⊆ w228282.v460018 𝔨 T ↔ w481299 𝔩 T ≤ w481299 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.w077218 g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (w481299 𝔩 T) ≤ finrank ℂ (w481299 (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem w439676 (h : w228282.w496948 𝔩 T) (h' : w228282.w496948 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : w228282.w496948 𝔪 T) (s : w228282.v460018 𝔩 T ⊆ w228282.v460018 𝔪 T)
    (s' : w228282.v460018 𝔨 T ⊆ w228282.v460018 𝔪 T) : w228282.v460018 (𝔩 ⊔ 𝔨) T ⊆ w228282.v460018 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.w077218 g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨w674330, w399631⟩ := i n
  have w514551 : finrank ℂ (w481299 (𝔩 ⊔ 𝔨) T) + finrank ℂ (w481299 (𝔩 ⊓ 𝔨) T) = finrank ℂ (w481299 𝔩 T) + finrank ℂ (w481299 𝔨 T) := w399631
  have w532452 := Submodule.finrank_sup_add_finrank_inf_eq (w481299 𝔩 T) (w481299 𝔨 T)
  rw [e] at w514551
  exact (w856841 a w674330 m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (w666415 le_sup_left T) (w666415 le_sup_right T)) (by omega)).ge.trans
    (sup_le ((w856841 a h m).1 s) ((w856841 a h' m).1 s')))
theorem w167992 {𝔲 : Sub r} (w419095 : w642562.w886607 𝔲) {γ : w467740 (g + r)} (i : w419489 γ) {c : ℕ} (h : w642562.w903345 𝔲 c T) : w642562.w903345 𝔲 c (w810138.v089970 γ.1 T) := by
  obtain ⟨𝔫, n1, w570428, w074350, w809400⟩ := h
  obtain ⟨w557982, c1⟩ := w648601 a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := w120770 a.G a.l i c1
  obtain ⟨w823203, -, w748634, -⟩ := t2 T n1.1
  have w874698 := ((w120770 a.G a.l i (w905032 a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have w673434 := ((w120770 a.G a.l i ((a.l.w207139 g r _ ((a.l.w051665 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨w557982, w823203 n1, by rw [← w748634, ← w874698]; exact Set.image_mono w570428, fun u => w074350 fun Z z => ?_, t1 c w809400⟩
  obtain ⟨Z', w617143, w020316⟩ := w673434.ge (u (w748634.le ⟨Z, z, rfl⟩))
  rwa [← w303234 a.G a.l i z.1, ← w020316, w303234 a.G a.l i w617143.1]
theorem w594553 (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 w271382 : Lie (g + r)) (𝔲 w200115 : Sub r) T T', w642562.w886607 𝔲 → w642562.w886607 w200115 → v811615 𝔮 𝔫 w271382 w200115 → v482476 g 𝔲 ≤ 𝔫 → w228282.w668408 𝔮 T →
    w228282.w496948 𝔫 T → T' ∈ w228282.v460018 𝔫 T → w228282.w668408 w271382 T' → w228282.v460018 𝔫 T ⊆ w228282.v460018 (w240665 𝔲 T) T → w117227 𝔫 N → w642562.w903345 w200115 c T' →
      ∃ 𝔪, w228282.w496948 𝔪 T ∧ v482476 g 𝔲 ≤ 𝔪 ∧ w228282.v460018 𝔪 T ⊆ w228282.v460018 (w240665 𝔲 T) T ∧ w228282.w457948 𝔫 T < w228282.w457948 𝔪 T ∧ w117227 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.w269173 g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.w269173 g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 w271382 𝔲 w200115 T T' w419095 w877816 s u w564880 n w w929072 w113447 sz ⟨𝔨, w456038, w475049, w303567, w824431⟩ => ?_⟩
  have w973823 := a.l.w077218 g r
  have w311857 := (a.l.w556812 g r).2.2
  obtain ⟨n', w247127, w187560⟩ := (w973823 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.w176739 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := w208700 a.l i
  have back : ∀ 𝔩, w228282.w496948 𝔩 T' → w117227 𝔩 (max N c) → ∃ w075773 ∈ 𝒩, ∃ w575188, w773707 (v886128 γ⁻¹.1) w075773 w575188 ∧ w228282.w496948 w075773 (w810138.v089970 γ.1 T') ∧
      w228282.v460018 w075773 (w810138.v089970 γ.1 T') = w810138.v089970 γ.1 '' w228282.v460018 𝔩 T' ∧ ∀ 𝔲, v482476 g 𝔲 ≤ 𝔩 → v482476 g 𝔲 ≤ w075773 := fun 𝔩 h z => by
    obtain ⟨w431854, c1⟩ := w648601 a.G γ 𝔩
    obtain ⟨t1, t2, w823203⟩ := w120770 a.G a.l i c1
    obtain ⟨w075773, m, -, x1, w838305, w862646⟩ := (hN _ _ hr (t1 _ z)).2 ((w823203 T' w.1).1 h)
    exact ⟨w075773, m, _, (w648601 a.G γ⁻¹ w075773).choose_spec, x1, w838305.trans (w823203 T' w.1).2.2.1.symm, fun 𝔲 e => w862646 𝔲 (t2 𝔲 e)⟩
  obtain ⟨w139789, m1, -, -, x1, w838305, w862646⟩ := back 𝔫 n' (w622667 sz (le_max_left _ _))
  obtain ⟨w132848, w066881, -, -, w223984, y2, -⟩ := back 𝔨 w456038 (w622667 w824431 (le_max_right _ _))
  have u1 : v482476 g w200115 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (w311857 T n.1).2.2.2.2.2 𝔲 w419095 |>.1
  have am' := am.w784722.1 (w113447 w)
  have w965897 := ((w973823 _ T (am.w831843 a.l)).2.1 T' (w113447 w)).2.1
  have km : w228282.v460018 𝔨 T' ⊆ w228282.v460018 (w240665 𝔲 T) T' := w475049.trans (by
    rw [w240665, sup_comm]
    exact w439676 a ((w311857 T' w.1).2.2.2.2.2 w200115 w877816).2.1 ((w311857 T' w.1).1.w831843 a.l) (w182339 a.l w200115 (w311857 T' w.1).1.2.1) (am'.w831843 a.l)
      ((w208748 u1 _).trans (by rw [w247127, w965897]; exact w113447)) (w208748 (am'.w731507 a.l) _))
  have w183657 : w228282.w496948 (w132848 ⊓ w139789.normalizer) (w810138.v089970 γ.1 T') ∧ w228282.v460018 w132848 (w810138.v089970 γ.1 T') ⊆ w228282.v460018 (w132848 ⊓ w139789.normalizer) (w810138.v089970 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
    have ap := (p2 _ x1.1).1.w682124 a.l x1
    obtain ⟨e1, e2, -⟩ := (w973823 w132848 _ w223984).2.2.2.1 _ (ap.w831843 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show w132848 ≤ 𝔭 from fun A h => (p1 A).2 (w223984.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono w475049).trans (((w120770 a.G a.l i (w905032 a.G a.l i w200115 w.1)).2.2 T' w.1).2.2.1.le.trans (w208748 (sup_le (ap.w731507 a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (w862646 _ u1 h))) ((w862646 _ u1).trans w139789.le_normalizer)
  have w131407 := (((w973823 w139789 _ x1).2.2.2.1 _ w183657.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := w648601 a.G γ⁻¹ (w139789 ⊔ w132848 ⊓ w139789.normalizer)
  obtain ⟨t1, t2, w823203⟩ := w120770 a.G a.l i' c1
  obtain ⟨w748634, -, w874698, -⟩ := w823203 _ x1.1
  rw [w303234 a.G a.l i w.1] at w748634 w874698
  have up : ∀ 𝔩, w810138.v089970 γ.1 '' w228282.v460018 𝔩 T' ⊆ w228282.v460018 (w139789 ⊔ w132848 ⊓ w139789.normalizer) (w810138.v089970 γ.1 T') → w228282.v460018 𝔩 T' ⊆ w228282.v460018 𝔪 T' :=
    fun 𝔩 h Z z => w874698.le ⟨_, h ⟨Z, z, rfl⟩, w303234 a.G a.l i z.1⟩
  have s1 := up 𝔫 (w838305.ge.trans (w208748 le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (w183657.2.trans (w208748 le_sup_right _)))
  obtain ⟨w087246, w105579, w358612⟩ := (w973823 𝔪 T' (w748634 w131407)).2.1 T (s1 (w247127.ge (w529582 _ n.1)))
  refine ⟨𝔪, w087246, t2 _ ((w862646 _ u).trans le_sup_left), ?_, not_le.1 fun le => w303567 ?_, w622667 (t1 _ (hz _)) (b ⟨(w139789, w132848), ⟨m1, w066881⟩, rfl⟩)⟩
  · obtain ⟨w123794, c2⟩ := w648601 a.G γ (w240665 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (w120770 a.G a.l i c2).2.2 T' w.1
    have := w439676 a x1 w183657.1 inf_le_right (r1 (am'.w831843 a.l)) (by rw [w838305, ← r2, w247127, w965897]; exact Set.image_mono w113447)
      ((w208748 inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [w105579, ← w965897, ← w874698]
    rintro _ ⟨Z, w617143, rfl⟩
    obtain ⟨Z', w020316, rfl⟩ := r2.ge (this w617143)
    rwa [w303234 a.G a.l i w020316.1]
  · have e1 := w875499 a.l n' (w748634 w131407) s1
    have e2 := ((w973823 𝔪 T' (w748634 w131407)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.w536013 g r _ _ _ 𝔲 w200115 T T' s u w564880 w w929072).2.2]
    exact Set.subset_inter ((s2.trans e2).trans w247127.le) (w475049.trans (w208748 (sup_le (w929072.w731507 a.l) (s.le.2.2.2.trans inf_le_left)) _))
end
end w175273
