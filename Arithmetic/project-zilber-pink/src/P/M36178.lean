import P.M70619
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w380002
open Matrix w581521.w063846

theorem w225675 (w924829 : F.w311857) {D : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ} (hn : D.w496948 U y) {w : w295602 D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.w481399 U := by
  obtain ⟨N, p, k⟩ := (w924829 D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := w404253 w w
  obtain ⟨b, w747348, w583709⟩ := k A
  rw [← w015175 q, ← w015175 p, ← e, ← add_sub_cancel (w684624 b) (_ • _)]
  refine Submodule.add_mem_sup w747348 (L.w860166.2 fun s a => v286093.w458269 hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ w747348)
  rw [L.w519622, w583709 _ (hn.2.1 s a t c), neg_zero]

theorem w383179 (w924829 : F.w311857) (w485162 : F.w814132) (c2 : F.w171972) (m0 : v132643) : w998768 := by
  intro D T σ x' x u U U' B m ht hg hx' w995028 ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ w986635 (U ⊔ D.w481399 U), ad D.L w691908 (v080706 u *ᵥ w342685 a) *ᵥ y ∈ w986635 U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.w819044 w.i, w418018, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.w499190 3, v089970 β x ∈ D.v460018 U x ∧ (0 < N → w217210 N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (v286093.v834731 x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := w995028 N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => w917721 (w587449 (w125699 r) w608540) (s N p)⟩
    choose β w747348 w583709 w462446 using this
    have e := w254000 w462446
    rw [w001372, w001372, w302944] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, w035830, mul_sub, mul_one, sub_mul, w430843, e,
      mul_assoc, w.i, mul_one, ← w762015, ← w233433]
    refine (w986635 U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← w331823, ← w349372]
    refine w815107 fun N => ?_
    obtain ⟨s, s1, z, w617143, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (w747348 N) ht (hg.2 _ (w747348 N) (w583709 N))
    rw [show w684624 (((β N).1 - 1) *ᵥ a) = w430843 (β N) *ᵥ w684624 a - w684624 a by
      rw [sub_mulVec, one_mulVec, w430843, ← w680328]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z w617143,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine w150641 w.c (((w485162 D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((w986635 U).comap (v080706 u).mulVecLin).restrictScalars ℚ).comap w342685))
  rintro _ ⟨a, k, b, l, rfl⟩
  show v080706 u *ᵥ w342685 _ ∈ w986635 U
  rw [← w016542, ← w418018, w.h.w059037]
  refine key a k _ fun φ => w225675 w924829 ht.1 fun s c => ?_
  rw [← w610057, ← w418018, L.w605519]
  exact neg_mem (key b l _ (w690374.2 (Submodule.mem_sup_left c))) φ

end w581521.w234091.w380002
