import P.M12175
import P.M77839

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w027281
open w581521 w399838.K w399838.w060607 Matrix w581521.w632733.K w581521.w569026.w725121 w581521.w569026.w708367
open w810138 (w478944)
open W (w039537 w093127 v200799 w921278 v426578)
variable {D : w063846} {t α : w427199 D.n ℚ} {y : w295602 D.n ℝ} {B B' N M k k' : ℕ} {f g : w295602 D.n ℝ → ℂ}
def w300491 (t : w427199 D.n ℚ) (B : ℕ) (y : w295602 D.n ℝ) : Prop := ∃ l, w926680.w925012 D B t l ∧ w039537 l y = y ∧ W.w467740 D B y
def v528738 (M k : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := D.w387038 M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem w300491.mono (h : w300491 t B y) (l : B ≤ B') : w300491 t B' y := h.imp fun _ u => ⟨w921753 u.1 l, u.2.1, w871686 u.2.2 l⟩
theorem w300491.v509008 (h : w300491 t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem w300491.v481252 (gp : w926680.v508713) (a : D.v463352 D α) (m : w093127 α ∈ W.w997872 D) (d : w921278 N α) (d' : w921278 N α⁻¹) (h : w300491 t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : w300491 t B' (w039537 α y) := by
  obtain ⟨u, ⟨β, ⟨w747348, w583709, w462446⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (w439204 a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨w846888 a w747348, (congrArg (· ∈ W.w997872 D) (L.w932100 α β)).mpr (((gp D).2.2.1 _ m).2.2 _ w583709),
    w278755 (v481606 d w462446) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← w528135, mul_assoc, i, mul_one, w528135, e'], w871686 (w626678 a d d' s) l'⟩
theorem v528738.mul (w059037 : w632733.w363655) (h : v528738 M k f) (h' : v528738 M k' g) : v528738 M (k + k') fun y => f y * g y := ⟨w186267 h.1 h'.1, by_contra fun n =>
  (w979629 w059037 h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem w673240 (h : D.w387038 M k f) (h' : D.w387038 M k g) : D.w387038 M k fun y => f y - g y :=
  ⟨(w964983.P.w902096 D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem w620145 {w r : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (E : v200799 D M w z B) (l : B ≤ B') : v200799 D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.w357546, E.sep, E.w729444, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.w749805, E.w030417, E.w978679⟩
theorem w011351 (h : w599178 B α) : w921278 B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((v783589.w085240 B _ (w891315.w174985 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem w479638 {F : ℕ → ℕ} (g : w265480 F) (b : w524132 B) : ∃ s : Sc, (∀ j, s.v836415 j = F^[j] B) ∧ (∀ j, F (s.v836415 j) = s.v836415 (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.v836415 j) ≤ s.v836415 (i + j) := ⟨w601798 g b, fun _ => rfl, fun j => ((w601798 g b).v639272 j).symm, fun i j _ h =>
  (w349825 g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem w190975 : w164137 := fun w059037 gp iso w443571 w795022 w573290 w721173 w217597 w177191 F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → w926680.w816164 D (D.w499190 M) b := fun p d i => ⟨(w441847 p d).1, (w441847 p d).2.1, (w441847 p d).2.2.trans i⟩
  have w743629 : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.w387038 M k f → v528738 M k' V →
      (∀ y, w300491 t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i w219224 a v h =>
    (w979629 w059037 a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ w219224 _ (lv p d i) (w484330.2 (w186267 a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, w476996⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, w292586, -⟩ := w479638 g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.v836415 j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := w476996 (F (s₀.v836415 3)) ((b₀ _).trans_eq (w292586 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, w620145 E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, w592866, w537118⟩ := w479638 g (le_trans Q.sd.1 (le_trans hB hB'))
  have w833695 : ∀ j, s₀.v836415 j ≤ s.v836415 j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.v836415 j := fun j => (b₀ j).trans (w833695 j)
  have w744003 : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := w177191 D B' y ⟨le_trans Q.sd.1 w744003, ⟨Q.sd.2.1.1.trans w744003, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 w744003)⟩,
    fun i => w758391 (Q.sd.2.2 i) w744003⟩ cm
  have : w219439 s (A 20 B') 3 := ⟨(w349825 g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, w271445, hs⟩ := w721173 D α _ N.1.1 (w011351 a1) (w011351 a2)
  have mv : ∀ {x}, w300491 t (F (s.v836415 17)) x → w300491 t (s.v836415 21) x ∧ w300491 t (s.v836415 21) (w039537 α x) := fun h => by
    rw [w592866] at h
    exact ⟨h.mono s.up, h.v481252 gp N.1.1 N.2.1 (w011351 a1) (w011351 a2) (o097893 s _ _) (o097893 s _ _)⟩
  have : w219439 s q 5 := ⟨ql.trans (o097893 s _ _)⟩
  have n₀ : w219439 s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : w219439 s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : w219439 s D.n 0 := ⟨n₀.le.trans (w833695 0)⟩
  have : w219439 s (v426578 D) 0 := ⟨w221502.trans (o097893 s _ _)⟩
  have : w219439 s M 0 := ⟨m₀.le.trans (w833695 0)⟩
  have L₁ : v080436 (M * q) (s.v836415 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, o097893 s _ _⟩
  obtain ⟨w₁, em₁, w390834⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, w658455, w322794, k₁, n₁, p₁⟩ := w390834 (s.v836415 21) s.up
  obtain ⟨r', z', u', v', w341340, w609610, k', n', p'⟩ := w476996 (s.v836415 21) (b 21)
  have E₁ := em₁ _ _ w658455 w322794
  have E' := em _ _ w341340 w609610
  replace n : v528738 M u v := ⟨w484330.1 n.1, n.2⟩
  replace n' : v528738 M u' v' := ⟨w484330.1 n'.1, n'.2⟩
  replace n₁ : v528738 (M * q) u₁ v₁ := ⟨w484330.1 n₁.1, n₁.2⟩
  replace p : ∀ x, w300491 t (F (s₀.v836415 3)) x → v x ≠ 0 → w119390 (s.v836415 22) (z x) := fun x ⟨l, c⟩ h =>
    w034230 (p l x c.1 c.2.1 c.2.2 h) (by rw [w292586, w292586]; exact (w833695 _).trans s.up)
  replace p' : ∀ x, w300491 t (s.v836415 21) x → v' x ≠ 0 → w119390 (s.v836415 22) (z' x) := fun x ⟨l, c⟩ h => w034230 (p' l x c.1 c.2.1 c.2.2 h) (w592866 21).le
  replace p₁ : ∀ x, w300491 t (s.v836415 21) x → v₁ x ≠ 0 → w119390 (s.v836415 22) (z₁ x) := fun x ⟨l, c⟩ h => w034230 (p₁ l x c.1 c.2.1 c.2.2 h) (w592866 21).le
  clear em em₁ w476996 w390834 Z w658455 w322794 li
  have f₀ : ∀ {x}, x ≤ F B → w219439 s₀ x 1 ∧ w219439 s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (w833695 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : w219439 s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (w592866 6).le⟩
  have : w219439 s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (w592866 6).le⟩
  have : w219439 s u₁ 7 := ⟨k₁.trans (w592866 6).le⟩
  have w273546 : ∀ x ∈ D.X, w039537 α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have w044465 : ∀ x ∈ D.X, w478944 (z' (w039537 α x)) (j x ^ w • z' (w039537 α x)) := fun x hx => ⟨_, pow_ne_zero _ (w271445 x hx), rfl⟩
  obtain ⟨w398810, fx⟩ := w217597 D M w r' z' (fun x => j x ^ w • z' (w039537 α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.w357546 i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (w938093 E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (w273546 x hx)) (by positivity)⟩ w044465
  obtain ⟨nz, ind, -⟩ := w795022 D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) w398810
  have V : v528738 (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (w039537 α x))) :=
    n₁.mul w059037 (v528738.mul w059037 ⟨w414554 n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : w039537 α⁻¹ x ∈ D.X := (w886663 N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (w271445 _ c)) (by
        rw [← w528135, w439204 N.1.1, show w039537 1 x = x from (congrArg (· *ᵥ x) w581521.L.w261683).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have w685942 := w573290 D (D.w499190 (M * q)) _ _ _ (s.v836415 9) (s.v836415 14) (s.v836415 23) {x | w300491 t (F (s.v836415 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (w039537 α x))) ≠ 0}
    (fun _ h => h.1.v509008) (s.w774495 _) (o097893 s _ _) s.up (o097893 s _ _) (fun i => w484330.2 (w398810.1 i))
    (fun k n f c d => (Q.dim (s.v836415 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (o097893 s _ _)) c d).trans_eq (by rw [w592866])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      w034230 (w300552 (s.w774495 22) (nz x h.1.v509008) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (w888275 (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (w044465 x h.1.v509008))) (w537118 1 22 1 (by omega)))
    fun i hi f c h => have : w219439 s i 14 := ⟨hi⟩
      w743629 (s.v836415 17) (b 17) L₁.1 L₁.2.1 (o097893 s _ _) (o097893 s _ _) (w484330.1 c) V h
  have ay : w119390 (s.v836415 26) (z' y) := w034230 (w473578 (s.w774495 24) (o097893 s _ _) (o097893 s _ _) iso (P.w377051 w685942 (w537118 1 23 1 (by omega))) (w096560 E₁ hy) (w096560 E' hy)
    fun c₁ c w087246 q => ⟨w300213 hy (w212226 w087246 q (v749107 (w603763 (w044465 y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c w087246 q⟩) (w537118 2 24 16 (by omega))
  clear w685942 fx w398810 V nz ind
  choose L₀ hL using fun i => w609610.2 _ (E.w357546 i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, w823203⟩ := w856998 (S := {x | w300491 t (F (s₀.v836415 3)) x ∧ v x * v' x ≠ 0}) (s.w774495 22) (o097893 s _ _) (o097893 s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [w292586]; exact (w833695 _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => w096560 E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.v509008
  have w785716 : ∀ i, D.w387038 M w fun x => (T *ᵥ z' x) i := fun i => w249380 Finset.univ fun l _ => w793679 (T i l) (E'.w357546 l)
  obtain ⟨τ, hτ⟩ := w443571 D _ _ w r (fun x => T *ᵥ z' x) z (w441847 L.1 L.2.1) (fun i => ⟨w484330.2 (w785716 i), w484330.2 (E.w357546 i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => w569026.w544176.w091202 (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (w743629 (s₀.v836415 3) (b₀ 3) L.1 L.2.1 (o097893 s₀ _ _) (o097893 s₀ _ _) (w673240 (w186267 (w785716 i) (E.w357546 l)) (w186267 (w785716 l) (E.w357546 i))) (n.mul w059037 n')
        (fun x h => sub_eq_zero.2 (w823203 x h i l)) x hx)
  have pa : w478944 (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 w341340 (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact w034230 (w888275 (w070023 (s.w774495 26) (o097893 s _ _) (fun i => w758391 (t2 i) ((w537118 1 22 4 (by omega)).trans s.up)) ay (w153357 pa (w096560 E hy))) (w603763 pa))
    (((w537118 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end w399838.w561525.w027281
