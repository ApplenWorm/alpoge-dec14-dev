import P.M10000
import P.M81729

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A.K
open Matrix w581521.L Module Polynomial
open w581521.w209888 (w579530 wt v817048 w831843 w415322 w219048 v212767 w505629 w985757)
open Algebra (adjoin)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {A M N : w427199 n K} {V W I w206272 : w579530 n K} {a b c s h u v w x y z : w295602 n K}
  {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
theorem lift (G : ℤ → w579530 n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ w997872 L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, w247127, w187560⟩ := w346857 ((w997872 L h (k - 1 ≤ ·)).map (w760178 L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (w399985 (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show w760178 L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace w187560 : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := w187560
    rw [← sub_add_cancel v w]
    exact add_mem (w399985 le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -w187560)) w247127
omit [CharZero K] in
theorem v791119 {k : ℤ} (m : v ∈ w997872 L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ w997872 L h (k + 1 ≤ ·) :=
  w346857 ((w997872 L h (k + 1 ≤ ·)).comap (w760178 L h - (k : K) • LinearMap.id (R := K) (M := w295602 n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show w760178 L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (w399985 t g)]) m
variable (L h) in
theorem w066308 : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ w997872 L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ w997872 L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ w997872 L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := w314679 L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨w055699 (fun _ => And.right) (p2 _ x m).1, w315486 (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from w346857 ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (w346857 ⊥ (fun i t => by omega) (p2 (· = 0) y (w624824 rfl e)).2)).symm
include w513829
theorem w280993 (i : v413950 L I) (d : v593690 (ad L K a)) (w845128 : a ∈ I) (f : v817048 L h = ⊤) (m : a ∈ w997872 L h (0 ≤ ·)) : ∃ h' ∈ I, v817048 L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, w997872 L h (k ≤ ·) ⊓ I ≤ w997872 L h' (k ≤ ·) := by
  obtain ⟨M, m1, w066881⟩ := d.w883369
  have u : M *ᵥ ad L K a *ᵥ h ∈ w997872 L h (1 ≤ ·) := w006465 m1 (fun v => w991451 (fun i j s t => by omega) m) _ (by
    rw [w605519]; simpa using v791119 m)
  obtain ⟨h', h1, h2⟩ := w321762 w513829 i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← w550753, (h2 w t).2]
  obtain ⟨l, g⟩ := w617935 (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => w997872 L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, w550753, sub_mulVec, sub_right_comm]
      exact sub_mem (v791119 t.1) (w991451 (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => w033576.2 ?_, (e a w845128).trans (w820623 (w066881 h).1), k⟩
  obtain ⟨w, w247127, w187560⟩ := w321762 w513829 i v
  rw [← sub_add_cancel v w]
  exact add_mem (w624824 trivial (w820623 (w187560 h' h1).2)) (w315486 (fun _ _ => trivial) (k (-l) ⟨w346857 _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => w399985 t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (w545043 f w), w247127⟩))
omit w513829
theorem w969577 : w505629 := by
  rintro n L K _ _ _ I ⟨J, w513829⟩ hI w206272 lt a w845128 s - sp w382937
  have i := w856195.1 hI.prop.2
  have d := w210344 sp
  have w951349 := w776193 w513829 i d lt.le w845128 w382937 (s a w845128)
  have ta : ∀ t ∈ w268332 L I a, ad L K a *ᵥ t = 0 := fun s m => w820623 (w063307 w513829 m.2 (w567354 a))
  have w747348 : ∀ x ∈ w206272 ⊔ w268332 L I a, ∀ y ∈ w206272 ⊔ w268332 L I a, ad L K x *ᵥ y ∈ w206272 := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, w063307 w513829 g.2 (ta u k), add_zero, w605519 x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (w006465 k.2 (s a w845128) x e))) (w006465 g.2 (s a w845128) y f)
  have l1 : w206272 ≤ w206272 ⊔ w268332 L I a := le_sup_left
  have w079641 : w268332 L I a ≤ w206272 ⊔ w268332 L I a := le_sup_right
  have w166225 : w206272 ⊔ w268332 L I a ≤ I := sup_le lt.le inf_le_left
  have w285968 : w206272 ⊔ w268332 L I a = w206272 ⊔ Submodule.span K (w219048 L I a) := congrArg _ (Submodule.span_eq (w268332 L I a)).symm
  generalize w206272 ⊔ w268332 L I a = H at w951349 w747348 l1 w079641 w166225 w285968
  have w583709 := fun x e y f => l1 (w747348 x e y f)
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := K) w513829
  replace w802905 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, w496529 L x z = 0 := w802905
  have w962180 : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (w802905 _ _).2 fun y g => neg_eq_zero.1 ((w090977 w y x).symm.trans ((w802905 _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, w066881⟩ := d.w883369
  have w005041 := fun x e => w006465 m1 (w583709 a (l1 w845128)) x e
  have w093127 := fun x e => w006465 m1 (w962180 a (w583709 a (l1 w845128))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (w760178 L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (w760178 L a) := fun w e f x g => ⟨w962180 w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [v511422, f, show ad L K a *ᵥ x = 0 from g.2, w611040, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := w810068 w513829 (V := H ⊓ o H) (fun x e => w962180 x (w583709 x e.1)) fun z e => w701478 w513829 (w583709 z e.1) fun w f => by
    have w661122 : ad L K a *ᵥ w ∈ H := by rw [w605519]; exact neg_mem (f a (l1 w845128))
    have z0 := sub_mem e (w093127 _ (w962180 a (w583709 a (l1 w845128)) z e))
    have := w232229 (V := H ⊓ o H ⊓ LinearMap.ker (w760178 L a)) (fun x g => nz x (w583709 x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, w823203⟩ := w951349 x g.1.1 g.2
      rwa [w910997 w513829 i d t1 fun u k => by simpa [w405808 t, (w802905 _ x).1 g.1.2 u (w079641 k)] using w823203 u (w079641 k), sub_zero] at t2)
      (nz _ (fun x g => by rw [w550753, sub_mulVec]; exact sub_mem (f x g) (w583709 _ (w005041 _ w661122) x g)) (w066881 w).1) ⟨z0, (w066881 z).1⟩
    rw [map_sub (w496529 L), LinearMap.sub_apply, (w802905 _ _).1 z0.2 _ (w005041 _ w661122), sub_zero, map_sub, (w066881 z).2, sub_eq_add_neg, ← w090977,
      (w802905 _ _).1 (w093127 z e).2 _ w661122, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, w731638, w969539⟩ := w280993 w513829 i d (lt.le w845128) h1 (h3 a (w962180 a (w583709 a (l1 w845128))))
  have hg : ∀ x ∈ H, x ∈ w997872 L h (0 ≤ ·) := fun x e => w969539 0 ⟨h3 x (w962180 x (w583709 x e)), w166225 e⟩
  have w510753 : ∀ x ∈ H ⊓ o H, x ∈ w997872 L h (· > 0) := fun x e => w969539 1 ⟨h2 e, w166225 e.1⟩
  obtain ⟨π, p1, p2, w042049⟩ := w066308 L h
  have w182631 := fun x e => p2 x (hg x e)
  have w682313 : ∀ x ∈ H, π *ᵥ x ∈ w997872 L h (0 ≤ ·) := fun x e => w624824 le_rfl (w182631 x e).1
  have w456816 : ∀ t ∈ w268332 L I a, ad L K h *ᵥ t = 0 := fun t e => w820623 (w063307 w513829 e.2 (w820623 w731638))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (w538570 w206272).le ((w802905 _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (w182631 x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, w079641 e, w042049 b b (w456816 b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => w421736 w513829 (d.v376620 e.2) fun u f g => Submodule.subset_span ⟨⟨w172353 w513829 i e.1 f, w547646 e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨w006465 p1 (i h) x (w166225 e), End.mem_eigenspace_iff.2 ((w182631 x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (w166225 k)
      rwa [mulVecLin_apply, w042049 y y (by rw [← t]; exact (w182631 w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, w780697⟩ := w321762 w513829 i z
    obtain rfl := w205678 w513829 i u1 fun y k => w820623 (w664541 w513829 i _ (i y u u1) fun w t => by
      have := (w780697 _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, w405808, (w802905 _ z).1 g _ (w747348 y (ih y k) w (ih w t)), zero_sub, ← w090977] at this)
    simpa using (w780697 x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, w583709 x e y f, w042049 _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [v511422, (w182631 x e).1, (w182631 y f).1, w611040, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← w550753, ← mulVec_sub]
    exact add_mem (w991451 (fun i j s t => by omega) (w182631 x e).2 (hg y f)) (w991451 (fun i j s t => by omega) (w682313 x e) (w182631 y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, w285968.le e, _, neg_mem (w182631 x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine w042049 x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine w510753 x ⟨e, (w802905 _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, w676869 (fun i j s t => by omega) (hg y g) (w182631 x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, w676869 (fun i j s t => by omega) (w182631 y g).2 (w682313 x e), zero_add, zero_add, w405808]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (w005041 _ (w583709 a (l1 w845128) x e))
    obtain ⟨t, t1, -, w823203⟩ := w951349 _ x0 (w066881 x).1
    have w412269 := fun v => w991451 (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 w845128))
    have := w006465 m1 w412269 _ (w412269 _ (w182631 x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, w042049 x t (w456816 t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (w510753 _ ⟨sub_mem x0 (w079641 t1), (w802905 _ _).2 w823203⟩) this)]

theorem w533946 : w209888.w283632 := by
  rintro n L K _ _ _ I ⟨J, w513829⟩ - w206272 a w845128 h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : w249114 L (b + u) b := w458059 (w399985 le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have w691979 := s a ((tor a).1 ⟨w845128, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, w823203⟩ := v675756 w513829 (w210344 sp)
  obtain ⟨c, c1, c2, w915672⟩ := w635027 w513829 b
  obtain ⟨t', r1, r2, w080042⟩ := v675756 w513829 c2
  have w321856 := w006465 c1 (s b m)
  have w246440 := w063307 w513829 c1 (w567354 b)
  have c0 := w063307 w513829 r1 (w567354 c)
  obtain ⟨w, w247127, w187560⟩ := v989340 s nd w321856
  have w110838 : IsNilpotent (ad L K (c - w)) := w701478 w513829 (N := V) (fun x e => by rw [(w187560 x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, w223984, y2⟩ := v989340 s nd e
    have := w999931 (x := z - y) (by rw [mulVec_sub, (y2 b m).2, w820623 (w063307 w513829 c1 (w820623 (y2 b m).2)), sub_self]) w915672
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show w496529 L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, w405808 y, (w187560 y w223984).1, map_sub, this, (y2 w w247127).1, sub_self, add_zero]
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := K) w513829
  replace w802905 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, w496529 L x z = 0 := w802905
  obtain ⟨π, -, p2, -⟩ := w066308 L t'
  obtain ⟨x, ⟨x1, w838305⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((w538570 (V ⊓ w997872 L t (0 ≤ ·) ⊔ V ⊓ w997872 L t' (· > 0))).le ((w802905 _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := w582146 V nd z
      replace g : ∀ x ∈ V, w496529 L z x = w496529 L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((w405808 z x).trans ((w802905 _ z).1 e x k'))
      have n1 := w268214 (w065835 t2 nd (w006465 t1 w691979) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, w315486 (fun i j => by omega) j⟩))
      obtain ⟨w087246, w105579⟩ := p2 v (w065835 r2 nd (w006465 r1 w321856) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, w315486 (fun i j => by omega) j⟩))
      have := (w187560 v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w w247127, w405808, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, w676869 (p := (· = 0)) (fun i j s t => by omega) (w624824 rfl c0) w105579,
        w999931 (w080042 _ w087246) (w210519.2 ((w458059 (w624824 le_rfl w087246) w105579).ad.symm.trans (w210519.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := w066308 L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨w006465 p1 (w006465 t1 w691979) x x1, w823203 _ (p2 x w838305).1⟩, s0.trans ((w652621 w513829 w246440 w915672).trans
    ((w458059 (y := c - y) (w624824 le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((w652621 w513829 (w820623 (by
      rw [← sub_add_cancel (c - y) x, w512220, add_mulVec, w567354, sub_sub, add_comm y, (w187560 x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (w458059 (w624824 le_rfl (p2 x w838305).1) (p2 x w838305).2))))⟩

end w581521.LT.A.K
