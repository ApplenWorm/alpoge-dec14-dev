import P.M39514
import P.M17472
import P.M29335
import P.M77963
import P.M93026
import P.M81562
import P.M95035
import P.M62253
import P.M64376
import P.M24816
import P.M64728
import P.M53171

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.Q
open w581521 w581521.L w581521.w234091 w581521.w234091.w763171 w581521.Top.w782741 Matrix MvPolynomial w399838.K w424436
variable {D H : w063846} {U : w508236 D.n} {y z : w295602 D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem w242444 {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.w107538 U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem w466488 (h : D.Sub U) : D.w107538 U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem w787984 : ∀ x ∈ w398963 U, ∀ x' ∈ w398963 U, ad D.L ℝ x *ᵥ x' ∈ w398963 (D.w107538 U) := w359305 fun _ a _ b => w663332 (w242444 a b)
theorem w345277 (h : D.w668408 U y) : D.w496948 (D.w107538 U) y :=
  ⟨h.1, fun _ a _ b => w242444 (w466488 h.2.1 a) (w466488 h.2.1 b), fun _ a => w787984 y h.2.2 _ (w663332 (w466488 h.2.1 a))⟩
theorem v989340 (h : D.w668408 U y) {x} (a : x ∈ U) : ∃ v ∈ D.w107538 U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := w582146 (D.w107538 U) (fun w => v286093.w458269 (w345277 h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (v286093.w458269 (w115923 h)
    (h.2.1 u b _ (sub_mem a (w466488 h.2.1 v1))) fun c q => ?_))⟩
  rw [w519622, v2 _ (w242444 b q), neg_zero]
theorem w396367 (h : D.w668408 U y) : D.w107538 (D.w107538 U) = D.w107538 U := (w466488 (w345277 h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := v989340 h a
  obtain ⟨w, w247127, w187560⟩ := v989340 h b
  rw [w187560 x a, w605519, v2 w (w466488 h.2.1 w247127)]
  exact neg_mem (w242444 w247127 v1)))
theorem w373349 (h : D.w668408 U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, w343542 α * ad H.L ℝ x = ad D.L ℝ (w343542 α *ᵥ x) * w343542 α)
    (e : D.w107538 U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - w343542 α *ᵥ H.y₀) * w343542 α = 0) :
    w271790 H D α (y - w343542 α *ᵥ H.y₀) ∧ v232593 D.L D.y₀ U = (w343542 α *ᵥ · + (y - w343542 α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have w484899 : ∀ x, x ∈ w398963 (D.w107538 U) ↔ ∃ z, w343542 α *ᵥ z = x := fun x => by
    rw [e, w211200]; exact exists_congr fun z => and_iff_right w889875
  have le : ∀ x, w343542 α *ᵥ x ∈ w398963 U := fun x => w156905.2 (w466488 h.2.1) ((w484899 _).2 ⟨x, rfl⟩)
  have k : ∀ Y, w343542 α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - w343542 α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (w343542 α *ᵥ Y)) *ᵥ y := fun Y => by
    have := w477719 (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := w343542 α) (A' := ad D.L ℝ (w343542 α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [w550753, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [w605519, w605519 (w343542 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, w343542 α *ᵥ x + (y - w343542 α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := w777968 (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ w421469 _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.w791781.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := w990276.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := v989340 h (m ψ)
    obtain ⟨w, o⟩ := (w484899 _).1 (w663332 v1)
    rw [v2 _ (m φ), ← w194913, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := w777968 h.1 (w383338 h.2.1) (w383338 h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (w484899 Y).1 (neg_mem_iff.1 (w936305.1 b ▸ w787984 y h.2.2 _ (w383338 h.2.1 y h.2.2 Y a)))
    exact ⟨_, w421469 Y x0, k Y⟩
theorem w384715 (w924829 : w581521.F.w311857) (sp : w792789) : w974839 := fun F g w833695 sub D R U sd u s ⟨y, w223984⟩ => by
  have sl := (w428210.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, w042049⟩ := (w833695 D R U U sl).2.2.2 u
  have w484899 : ∀ x, x ∈ w398963 U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [w352397 w042049, w211200, w891840]; exact exists_congr fun z => and_iff_right w889875
  have := v783589.w175094.w601798 g sd.1
  have : w387423 (w601798 g sd.1) D 0 := ⟨sd⟩
  have : w219439 (w601798 g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : w219439 (w601798 g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : w779472 ℝ (w601798 g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => w174985 (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨w223984, y2⟩, w501625⟩ := (w276988.w577477 (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (w244288 g sd.1 60)
    (o097893 (w601798 g sd.1) _ 60) (w402775 (w601798 g sd.1) 60) ⟨w223984.1, (w484899 y).1 w223984.2⟩).1
  have h : D.w668408 U y := ⟨w223984, s, (w484899 y).2 y2⟩
  replace w501625 : w734571 (F^[61] R) y := (w105967.1 w501625).mono ((w476376 g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := w852375 w924829 sp (w345277 h) (w396367 h)
  have e : D.w107538 U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (w352397 la).trans (Submodule.map_top _)
  have hq := w075682 hom ℚ
  rw [← w891840] at z
  obtain ⟨H', β, β', ψ, w747348, -, -, -, w810668, w623347, w355749, w331617, w709898⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (w398112.v857391 (w544209 inj)) hq
    (e ▸ u1.mono (up g R 1 61)) w501625 z
  rw [← e] at w709898
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [w331617, Matrix.mul_assoc, w747348.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ w733626 F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := w428210.1 w623347
  refine ⟨H', ψ.map Int.cast, _, w959608 (l 1 (by omega)) w623347, (w355749.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), w105967.2 fun k =>
    w060607.w758391 (w639463 g (w774495 g s1.1) (w501625.mono (up g _ 0 2) k) (w931953 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((w355749.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), w373349 h hom' (fun x => ?_) (w352397 w709898) ?_⟩
  · induction (w889875 : x ∈ w398963 ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [w506176, w691207, w691207, ← w932100, ← w932100, hom']
    | zero => simp [w611040]
    | add x y _ _ a b => rw [w512220, mulVec_add, w512220, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [w758509, mulVec_smul, w758509, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [w331617, w932100, ← mulVec_mulVec, ← Matrix.mul_assoc, show w343542 β *ᵥ _ = _ from w810668]
    exact (congrArg (· * w343542 β) z).trans (Matrix.zero_mul _)

theorem w829376 {t : w473129 D.n} (a : w323984 D.L D.y₀ t) (h : w271790 H D α z) :
    w271790 H D (w656176 ℚ t * α) (v089970 t z) ∧ ∀ x, w343542 (w656176 ℚ t * α) *ᵥ x + v089970 t z = v089970 t (w343542 α *ᵥ x + z) := by
  have e : w343542 (w656176 ℚ t) = w656176 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, w343542 (w656176 ℚ t * α) *ᵥ x + v089970 t z = v089970 t (w343542 α *ᵥ x + z) := fun x => by
    rw [w932100, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, w787498 a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.w791781.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [w932100, e, ← Matrix.mul_assoc, show ad D.L ℝ (v089970 t z) * w656176 ℝ t = _ from (w787498 a z).symm, Matrix.mul_assoc, h.w481399.1, Matrix.mul_zero]
  · rw [show v089970 t z = w343542 (w656176 ℚ t) *ᵥ z from e ▸ rfl, w717446, w717446, mulVec_mulVec, ← w787498 a, ← mulVec_mulVec, Top.U.w791781.1 h.w481399.2,
      mulVec_zero]
variable (lv : w581521.F.w249175) (w357546 : v568754.w846000) (w131407 : B.w645653)
include lv
theorem w365333 {M Γ} (M0 : 0 < M) (u : D.w499190 M ≤ Γ) (v : Γ ≤ D.w499190 1) : v724242 D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := w399838.F.index (D := D) lv M0
  ⟨fun _ g => v568754.v905798 lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include w357546 w131407
theorem v387518 (n1 : w810138.F.w966260) : w720146 := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := w131407 D Γ (w365333 lv M0 u v)
  obtain ⟨-, -, -, w570428, w074350⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : w989219 D.L D.y₀ Γ = w810138.F.w989219 D.X (v568754.w296653 D Γ) := by
    unfold w989219; rw [show v556251 D.L D.y₀ Γ = _ from funext fun W => propext (w357546 D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = w810138.F.dim D.X (v568754.w296653 D Γ) := by unfold dim v043199; rw [e]; rfl
  have p := (w074350 W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, w733592 D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, w733592 D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := w570428 _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold w316019 at *
  omega
theorem w228561 (w959335 : w288750) (w603763 : v568754.w812411) : w679081 := fun F g re w384715 D C M R sd w597550 l Γ u v S ⟨B, w747348, w583709, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := w597550.v956908 w597550
  have g' := g.tow265480
  have w592866 : w496833 R (Submodule.span ℚ (w684624 '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => w060607.w511838 (by exact_mod_cast w747348 a h i) (w424436.w583709 sd.1)⟩)
  change D.Sub (Submodule.span ℚ (w684624 '' B)) at w583709
  change S = w059429 Γ (v232593 D.L D.y₀ (Submodule.span ℚ (w684624 '' B))) at e
  generalize Submodule.span ℚ (w684624 '' B) = U at *
  subst e
  have b := w244288 g' sd.1
  rcases (v232593 D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, w059429]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [w428646 (b 99), w060607.w031921 (w424436.w583709 (b 99))]
  have c := (w959335 D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => v568754.w341202.2 fun γ h => v568754.w341202.1 e γ (u h))
    (((w603763 D Γ v).2.1 _).1 ((w357546 D Γ v _).1 ((w131407 D Γ (w365333 lv l.1 u v)).2.2.1 _ ⟨U, w583709, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := w384715 D R U sd w592866 w583709 o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (w389279 g' R))
  have w079641 : v080436 M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have w743468 := w959608 (up g' R 0 2) sd
  have w796779 := w959608 (up g' R 1 2) h1
  have r1 := (nm.nm D M _ w743468 w079641).r.trans (g.w085608 _)
  have d : w671894 (A 30 (F^[3] R)) (w547025 (w059429 Γ (v232593 D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, w823203⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := w829376 (v568754.v905798 lv t2) h4
    have sg : w943200 (F R) t.1 := fun i j => w060607.w511838 (t1 i j).1 (w424436.w583709 (b 1))
    have := v783589.w303121.w975141 (b 3)
    have : w219439 (w975141 (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : w219439 (w975141 (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ w796779 w079641).r.trans (g.w085608 _)⟩
    have : w219439 (w975141 (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := w399838.F.w474077 (nm.w779923 H D (w656176 ℚ t * α) (v089970 t z) M M _ w796779 w743468 w079641 w079641 (w047662 g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (w105967.2 (w931953 g' (b 1) n (sg.map (Int.castRingHom ℝ)) (w105967.1 h3))) p1) (g.w085608 _)
    simp only [p2] at dg
    have := (w673381.v376620 (s := w975141 (b 3)) dg).comp
    obtain ⟨k, w450000, w456038⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (v568754.w893910 lv t2 m.1) _ (v568754.w893910 lv (v a) m.1)).2
      ⟨_, w399838.F.w225675 lv t t2 _ w823203, by rw [← v568754.w963817, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', w838305, _, j, -, w271445, i⟩, c, c0, i'⟩ := (w946645 (w975141 (b 3)) 30 : w671894 _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, w547025 H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (v089970 t (w343542 α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 w450000, Prod.ext rfl (by rw [mul_smul, ← w456038])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u w823203)), _, h5.ge ⟨x', w838305, rfl⟩, rfl⟩, j, c * j, w271445, mul_ne_zero c0 w271445,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | v071449 (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ w059429 Γ (v232593 D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => w558391.w456392 p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => w558391.w199300 (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [w693945.w400815]
    exact (w349825 g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact w399838.F.w466768 (v783589.w455305 ℂ) v783589.w001567 (w693945.w641148 (b 3)) le_rfl (w693945.v381367 r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end w399838.Q
