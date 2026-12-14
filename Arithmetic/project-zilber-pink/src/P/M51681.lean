import P.M54772

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w761373
open Matrix Finset w581521.w851932 w581521.L w581521.w260135.A Filter Topology
variable {D : w063846} {U V : w508236 D.n} {x y : w295602 D.n ℝ}
theorem w713500 (h : U ≤ V) : D.w481399 V ≤ D.w481399 U := w848276 (h.trans (w848276 le_rfl))
theorem v253188 (w924829 : F.w311857) (h : D.w496948 U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.w481399 U := by
  obtain ⟨N, w314287, w807418⟩ := (w924829 D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := w234091.w404253 e e
  obtain ⟨b, m, o⟩ := w807418 A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, w860166.2 fun u p => v286093.w458269 h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [w519622, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem v383748 (w924829 : F.w311857) (w485162 : F.w814132) (w059456 : F.w406020) (w883369 : w234091.w792789) (Y : y ∈ D.X) : ∃ U x, D.v970510 U y ∧ x ∈ D.v460018 U y ∧ D.w296332 x ∧
    D.v804134 x ≤ D.v804134 y ∧ U ≤ D.v804134 y ∧ D.v804134 y ≤ U ⊔ D.v804134 x ∧ D.v804134 y ≤ w476996 y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.w481399 (D.w481399 (D.v804134 y)) → (∀ s ∈ D.w481399 (D.v804134 y) ⊓ D.w481399 (D.w481399 (D.v804134 y)), e ⬝ᵥ w825663 D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := w958473 Y
  obtain ⟨U, le, t, w⟩ := (w485162 D _ y).1 (w115923 A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (w059456 D).2.2 _ y A⟩
  have lx : D.v804134 x ≤ D.v804134 y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, w624511⟩ := (w883369 D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.w481399 U, a ⬝ᵥ w825663 D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((v286093.w330584 a c).symm.trans (w624511 U ((w485162 D U y).2 t).2.1 _ (w663332 p) _ (w663332 q)))
  have w962180 : ∀ a ∈ D.v804134 y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ w398963 U}) ⟨fun a p b q => k.2 fun u r => by
      rw [v511422, w605519 a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), w990276.2 fun φ => k.2 fun u r => by
        rw [w605519, ← w194913]; exact neg_mem (w990276.1 (t.1.2.2 u r) φ)⟩ p)
  have w059037 : ∀ a ∈ U ⊔ D.v804134 x, ∀ b ∈ U ⊔ D.v804134 x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [w512220, add_mulVec, mulVec_add (ad D.L ℚ a), w860166.1 (w864067 c.2 r) a p', add_zero, w605519 a]
    exact add_mem (w962180 _ (sup_le le lx q) u z) (neg_mem (w962180 _ (lx p') v q'))
  have l1 : D.v804134 y ≤ U ⊔ D.v804134 x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (w059037 a p b q), by
    rw [w384980]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (w958473 c.1).2.2⟩
  have w079641 : D.v804134 y ≤ w476996 y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := v253188 w924829 t.1 (w962180 a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, w860166.2 fun b s => v286093.w458269 t.1 (w059037 b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [w519622, w198395, w605519, o _ (neg_mem (w962180 b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, w079641, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := v253188 w924829 t.1 n
  have w456038 := sub_mem k (w848276 le_rfl (le q))
  have w475049 : e - u ∈ D.w481399 (D.v804134 y) := w848276 (w079641.trans (sup_le (inf_le_right.trans (w848276 inf_le_left)) (w848276 inf_le_right))) ⟨w456038, r⟩
  have := s2 _ ((s1 _).1 w475049) ((v286093.w330584 _ _).trans (by rw [sub_dotProduct, z _ ⟨w475049, w456038⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (w553964 : w938007) (P : v921748 l) (t1 : w700457) (w753228 : w234091.w706953) {S : w911996} {σ : w509195} {g g' : w427199 D.n ℚ_[l]} {X X' : w295602 D.n ℚ_[l]}
include w553964 t1 w753228
theorem w902116 (r : w892023 (S.C D) y σ g X) (t : D.v970510 U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.w481399 (D.w481399 (D.v804134 y)) := by
  have d := v201174 w553964 P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (w605519 _ _).trans (congrArg _ (w849442 (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (w395428.1 (d.int d (B := 1) (fun a p => ⟨s.w133764 (w753228 D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), w860166.2 fun a p => by rw [e, d.v407508 (r.1.v062926 t1 a p), w139163, neg_zero]⟩
theorem w033404 (pl : w435401) (w391106 : w573373) (lv : F.w249175) (c2 : F.w171972) (w915672 : F.w534748) (m0 : w234091.v132643) (r : w892023 (S.C D) y σ g X) (r' : w892023 (S.C D) x σ g' X')
    (t : D.v970510 U y) (m : x ∈ D.v460018 U y) {s} (s1 : s ∈ D.w481399 U) (s2 : s ∈ D.w481399 (D.v804134 y)) (w624511 : s ∈ D.w481399 (D.v804134 x)) {π} (p : w071842 π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (w161593 ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, w573381⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have w175595 := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (w573381 a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact v176317 v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : w427199 D.n ℚ_[l], w954675 D.L G → G *ᵥ w161593 _ s = w161593 _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (w161593 _ s))
    simp only [f, Matrix.map_mul, v620471, w957165] at this
    exact this)
  have cF : ∀ G : w427199 D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.w499190 3, w954871 l γ.1 *ᵥ w161593 _ s = w161593 _ s → (v036057 (π.map e) ((w954871 l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (w954871 l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← w756253 b (w084195 D.mem) (w924887 a) p.1 (z ▸ cm _ (w787498 a) f) p.2, w637770, ← z]; rfl
  have f := r.1.v062926 t1 s s2
  have f' := r'.1.v062926 t1 s w624511
  have a := cF _ (cm _ r.1.v080706 f)
  have a' := cF _ (cm _ r'.1.v080706 f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, w747348, w583709, -, w462446⟩ := (w391106 S D σ y y u k).2.2 U t
  have w810668 := (w915672 D _ σ y y u U _ k ((w915672 D _ σ y y u U U k (w753228 D _ σ y u U k t)).2.1 U' w747348)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left w810668).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (w583709.trans_le w810668))
  obtain ⟨x', -, v, w392221, w623347⟩ := w462446 x m
  choose! γ g1 g2 w731638 using w623347
  obtain ⟨β, w355749, -, w331617⟩ := (m0 D (w234091.w964141 (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [v286093.v834731])
  obtain ⟨w, kw, w507647⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, w534253⟩ := w943884 (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((w534253.mul T).v694194 (u' := fun _ => 1) w507647)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have w589606 : w842519 (fun N => (γ N).1) (w954871 l β.1 * g' * h) := ((w842519.mul (u := fun _ => β.1) tendsto_const_nhds T').mul w534253).v694194 fun N w314287 =>
    w234091.w566471.w545402.2 (by
      have := w234091.w566471.w545402.1 (w507647 N w314287)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← w234091.w566471.w545402.1 (w331617 N w314287), Units.val_one, mul_one, w234091.w566471.w545402.1 (w731638 N w314287), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, w954871 l (γ (l ^ k)).1 *ᵥ w161593 _ s = w161593 _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (w265582 (l := l) k)) t (g2 _ (w265582 (l := l) k))).2 s s1, ← w016347]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have w941228 := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp w589606) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have w117276 := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map w175595).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp w589606) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (w265582 (l := l) k)) (fγ k)).symm)
  have q : w954871 l β.1 * g' * h * g = w954871 l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : w427199 D.n ℚ_[l] => (v036057 (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, w642306 i a, det_mul, show (v036057 (π.map e) ((w954871 l β.1 * g' * h).map (e.comp P.j))).det = 1 from w117276,
    Matrix.map_mul, w642306 i a', det_mul, d1 β w355749 (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact w941228), one_mul, one_mul] at this
  have L := w199508 n1 ((v201174 w553964 P r.2).map w175595) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← v620471, ← v620471, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (w199508 n1 ((v201174 w553964 P r'.2).map w175595) i a')
theorem w301269 (pl : w435401) (w391106 : w573373) (lv : F.w249175) (w485162 : F.w814132) (c2 : F.w171972) (w915672 : F.w534748) (m0 : w234091.v132643) (sep : w973852) (w109143 : w851079)
    (a : w892023 (S.C D) y σ g X) (a' : w892023 (S.C D) x σ g' X') (t : D.v970510 U y) (m : x ∈ D.v460018 U y) (lx : D.v804134 x ≤ D.v804134 y) (le : U ≤ D.v804134 y)
    (w382937 : w380013.w871026 D V x) (lt : D.w481399 (D.v804134 y) ⊓ D.w481399 (D.w481399 (D.v804134 y)) ≤ V) (w685942 : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.w481399 (D.w481399 (D.v804134 y)) → (∀ s ∈ D.w481399 (D.v804134 y) ⊓ D.w481399 (D.w481399 (D.v804134 y)), e ⬝ᵥ w825663 D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ v015092 U := w101330.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, w207706⟩ := v761929 sep w109143 w382937
  obtain ⟨w747348, w583709⟩ := w902116 w553964 P t1 w753228 a t φ
  obtain ⟨w462446, w810668⟩ := w902116 w553964 P t1 w753228 a' (((w485162 D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine w685942 _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (w747348 u p) (w462446 u p)) (e ▸ sub_mem w583709 (w713500 (w713500 lx) w810668)) fun s p => ?_
  have q := w627977 (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ w825663 D.L ℂ *ᵥ w161593 ℂ s = 0 := by
    rw [w891079, ← mul_one (ad D.L ℂ (w161593 ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (w161593 ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨w674330, w399631⟩ := w207706 _ (filter_subset (ω · (w161593 ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, w550753, sub_mul, trace_sub, w033404 w553964 P t1 w753228 pl w391106 lv c2 w915672 m0 a a' t m (w713500 le p.1) p.1
        (w713500 lx p.1) w674330 fun Z n => w399631 Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show w825663 D.L ℂ = w693447 ℂ (w825663 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, w016347, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 w753228 w553964
theorem w670327 (pl : w435401) (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w059456 : F.w406020) (c2 : F.w171972) (w915672 : F.w534748) (m0 : w234091.v132643) (w748634 : w234091.w276988)
    (w883369 : w234091.w792789) (sep : w973852) (w109143 : w851079) (fin : w383877) (w113447 : w851932.w101002) (ln : w510712) (S : w911996) : w023149 S := by
  intro w553964 w391106 _ t1 w753228 en rc D y k l _ P h
  classical
  refine ⟨?_, w826854 w553964 P, fun k' a _ => w814196 w553964 P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, w079641, w685942⟩ := v383748 w924829 w485162 w059456 w883369 h.1
  obtain ⟨k', h', -⟩ := (w113447 D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := w248306 w553964 t1 w748634 fin w113447 w883369 en ln rc D x k' l P h' c
  obtain ⟨𝔱, w382937, lt⟩ := w973730 c.1 (U := D.v804134 x ⊔ D.w481399 (D.v804134 y) ⊓ D.w481399 (D.w481399 (D.v804134 y))) (w156905.2 le_sup_left (w958473 c.1).2.2)
    (w699883 (w864067 c.2) (inf_le_right.trans (w713500 inf_le_left)) (lx.trans (w848276 inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, w207706⟩ := v761929 sep w109143 w382937
  have w309973 : ∀ {σ g X g' X'}, w892023 (S.C D) y σ g X → w892023 (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ v015092 U := fun a a' =>
    w301269 w553964 P t1 w753228 pl w391106 lv w485162 c2 w915672 m0 sep w109143 a a' t m lx le w382937 (le_sup_right.trans lt) w685942
  have w979360 : v750528 (S.C D) k y P ≤ v015092 (D.v804134 y) := both w553964 P w748634 fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (w819045 le (w309973 a a')) (w819045 lx (H1 q))
  refine ⟨w979360, fun s n w η hw hz => ?_⟩
  have w882505 : v015092 (w476996 y) ≤ v015092 𝔱 := w819045 ((le_inf inf_le_right (inf_le_left.trans (w848276 le_rfl))).trans (le_sup_right.trans lt))
  have w541791 : v015092 (D.v804134 x) ≤ v015092 𝔱 := w819045 (le_sup_left.trans lt)
  obtain ⟨T, w377402⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ v015092 (w476996 y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (w377402.1 u).1).2.1) ⟨b, w377402.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (w882505 u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : w295602 D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ w447472 D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ v015092 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (w377402.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (w377402.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ v015092 (w476996 y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (w882505 p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((w377402.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have w141970 : U ≤ D.w107538 (D.v804134 y) := ((w485162 D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have w694113 : v015092 U ≤ LinearMap.ker Λ := w121806 fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (w161593 ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← w016347, w693447, v620471, w343292, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (w161593 ℂ b)), ← ((w207706 _ fun _ u => (w377402.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ v015092 (w476996 y), ω c' z ≠ η i z := by_contra fun e => o (w377402.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, w882505 v, fun e' => e (e' ▸ (w377402.1 u).2 z v), w028733 (w384097 inf_le_right (w627977 q) v)⟩) (w141970 p)
  choose v w573381 using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have w033666 : ∀ t ∈ v015092 (D.v804134 x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (w541791 p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (w377402.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      w573381 ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (w377402.1 j.2.2).1).2.2.2 z (w541791 p)).1, smul_mulVec]⟩)
    (fun a p => (w033666 a (H1 p)).trans (both w553964 P w748634 fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (w908449 (w819045 w079641 (w979360 q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (w694113 p2)) (w694113 (w309973 a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (w819045 w141970 p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le w694113 (fun t q => (w033666 t q).symm.trans (this q)) (w908449 (w819045 (inf_le_left.trans l1) p)))
theorem w509020 (pl : w435401) (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132) (w059456 : F.w406020) (c2 : F.w171972) (w915672 : F.w534748) (w207706 : w234091.w931733) (m0 : w234091.v132643) (k : w234091.K)
    (w130284 : w234091.w825489) (w159225 : w234091.w628073) (pc : w234091.w516496) (w748634 : w234091.w276988) (w883369 : w234091.w792789) (sep : w973852) (w109143 : w851079) (fin : w383877) (w113447 : w851932.w101002) (S : w911996) :
    w023149 S := w670327 pl lv w924829 w485162 w059456 c2 w915672 m0 w748634 w883369 sep w109143 fin w113447 (w783540 w207706 w924829 m0 k w130284 w159225 pc) S

end w581521.w260135.w761373
