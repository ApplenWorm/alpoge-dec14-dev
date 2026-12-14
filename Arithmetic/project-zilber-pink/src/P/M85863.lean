import P.M70628
import P.M42851
import P.M72294

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix Complex w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.L Filter Topology
variable {D : w063846} {s : w681938} {E : w196953 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ}
  {Z Z' a : w295602 s.s.N ℂ} {Λ : w476069.v574918 s.l} {U : w508236 D.n} {t : w295602 D.n ℤ}

theorem w000172 (h : w135607 s.H s.μ Λ Z) : w135607 s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem w782709 (h : w135607 s.H s.μ Λ Z) (k : w135607 s.H s.μ Λ Z') : w135607 s.H s.μ Λ (Z + Z') :=
  w734571.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem w056938 (h : w467740 s.H Λ q) (k : a ∈ w778375 s Λ) : q *ᵥ a ∈ w778375 s Λ := 
  show w734571 s.H Λ (q *ᵥ a) from h.v481252 (show w734571 s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem w752966 (k : a ∈ w778375 s Λ) : w135607 s.H s.μ Λ (v139598 s.H s.μ ℂ *ᵥ a) :=
  w664606 (by rw [mulVec_mulVec, v747052]) (w056938 (w752984 Λ.zero_mem _) k)
theorem w141844 : w599387 s Λ a ↔ ∀ Z, w135607 s.H s.μ Λ Z → v139598 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ w778375 s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [v139598, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem w451975 (h : w231902 s.H Λ q) (f : w925180 s.H s.μ q) (k : w599387 s Λ a) : w599387 s Λ (q *ᵥ a) := w141844.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((v288669.v011996.smul (-1)).ex (.const (q *ᵥ a))).v957874 (v139598 s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ w020213
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((w515073.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, w720762, one_mul] using (w113447 s).w814055 h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := w939312 ((w113447 s).w107602 (w000172 (w952639 l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (w113447 s).w641148 b u
  have := w752966 (w056938 (w939312 b ((w113447 s).w107602 w)).2 (w141844.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((w113447 s).w591590.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (w233688 (w671267 w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem w193731 (p : v071449 s E Z x) (p' : v071449 s E Z' x) (l : w135607 s.H s.μ ⊤ Z) (l' : w135607 s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := w443893 (w568379.2 p) (w568379.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := w106151.1 (w568379.2 p)
  have := (w113447 s).w767007 f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (w113447 s).w958366 (w782709 (w000172 l') l) (w000172 l), add_neg_cancel_right])
  rwa [← h.w410163 (w113447 s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.w410163, (w113447 s).w587601 (w782709 (w000172 l') l), mulVec_add, (w113447 s).w749617, zero_add, w303802 (w782709 (w000172 l') l),
    neg_add_eq_zero, eq_comm] at this
theorem w156161 : Submodule.span ℂ (v337716 '' (w398963 U : Set (w295602 D.n ℝ))) = v015092 U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => w101330.2 fun φ => w990276.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, w663332 a, rfl⟩))
theorem w688303 (G : v893965 D U t y) {v : w295602 D.n ℂ} (m : v ∈ v015092 U) : v ∈ w341874 D U t y := by
  have k : ∀ (b : w295602 D.n ℝ) (W : Submodule ℂ (w295602 D.n ℂ)), (∀ u ∈ U, v337716 (ad D.L ℝ b *ᵥ w729349 u) ∈ W) → ∀ v ∈ v015092 U,
      ad D.L ℂ (v337716 b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (v337716 b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, w108612, ← w801708]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [v337716, w729349, w684624])).trans (k (w729349 (w684624 t)) ⊥ (fun u a => by
    rw [w412362, G.2.2.1 u a]; exact funext fun i => by simp [v337716, w729349]) v m), fun x n => ?_⟩
  have := k x _ fun u a => w156161.le (Submodule.subset_span ⟨_, (w021238 (w115923 G.1) n).2.2 u a, rfl⟩)
  rw [w156161, v783488.w851393.w243478]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem w036984 (p : v071449 s E 0 x) (v : w295602 D.n ℂ) : v139598 s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = v139598 s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (v139598 s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 p
  obtain ⟨a, b⟩ := (w171840 (h.w246440 m)).1 u
  rw [← w854941.2.1, w285210, w854941.2.2] at a
  refine ⟨by rw [w992889, (h.w440131 _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((v783488.w851393.w736555
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [w992889, (h.w440131 _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem v833398 (A : w242892 s U t y Λ E) (l : w135607 s.H s.μ Λ Z) (p : v071449 s E Z x) (n : x ∈ D.v460018 U y) (b : w295602 D.n ℂ) :
    D.pm x *ᵥ b ∈ v015092 U ↔ v139598 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ w778375 s Λ := by
  have k := w036984 (w568379.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (w752966 (w056938 ((w113447 s).w107602 (w000172 l)).2 (A.2.2.le ⟨_, w688303 A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (w056938 ((w113447 s).w107602 l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (w113447 s).w881410 l, one_mulVec,
      mulVec_mulVec _ (v139598 _ _ _) (v139598 _ _ _), v747052, sub_self])))]
  exact w156161.le (g.2 x n)
theorem w413313 (A : w242892 s U t y Λ E) (h : w231902 s.H Λ q) (f : w925180 s.H s.μ q) : w242892 s U t y Λ (q * E) :=
  ⟨A.1, w020202 A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    w056938 h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (w056938 (w860305 h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (w433939 h), one_mulVec]⟩⟩
theorem w883369 (p : v071449 s E 0 y) : ∃ n, w135607 s.H (-s.μ) ⊤ n ∧ w925180 s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ v130047 s = E *ᵥ v337716 y ∧
    n = -I • (v130047 s - E *ᵥ v337716 y) := by
  have u := (w106151.1 p).2.2
  have l : w135607 s.H (-s.μ) ⊤ (-I • (v130047 s - E *ᵥ v337716 y)) := fun i e => w664606 (Λ := ⊤) (w718892.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (v130047 s - E *ᵥ v337716 y)) *ᵥ v130047 s = E *ᵥ v337716 y := by
    have w := u.wt w854941.1
    generalize v130047 s = c at w ⊢
    rw [v926915, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ v337716 y)) *ᵥ c = -(c - E *ᵥ v337716 y) := by
      rw [w605519, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, w758509, smul_mulVec,
      w567354, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (w113447 s).v480196.w107602 l
  exact ⟨_, l, (w680675 a.1.2 (mul_nonsing_inv _ (w433939 a))).2 (e.symm ▸ u), e, rfl⟩
theorem w667821 (ch : N.w722121) (p : v071449 s E 0 y) (e : E *ᵥ v337716 y = v130047 s) (m : x ∈ D.X) :
    w135607 s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ v071449 s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := w106151.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : w135607 s.H s.μ ⊤ (E *ᵥ D.co y x) := w664606 (by
    rw [← w854941.2.2, ← e, ← (h.w440131 _ _).2, ← w992889, c1]) fun _ _ => trivial
  refine ⟨l, (h.w601178 u k (w233688 (w671267 l)).1 (w233688 (w671267 l)).2).2 ?_⟩
  rw [N.w165337, w332363, h.w302158 k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ v337716 y by
    simp only [ex, w063846.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.w302158 k]
  exact c2
theorem w086941 (ch : N.w722121) (w924829 : F.w311857) (A : w242892 s U t y Λ E) : ∃ k, w231902 s.H Λ k ∧ w925180 s.H s.μ k ∧ (k * E) *ᵥ v337716 y = v130047 s ∧
    ∀ x ∈ D.X, x ∈ D.v460018 U y ↔ w135607 s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := w883369 A.2.1
  have n1 : w734571 s.H Λ (w113447 s).h := fun i b => (show s.H.wt i = 0 from (w113447 s).w337343 i b) ▸ Λ.zero_mem
  have w570428 : w734571 s.H Λ (E *ᵥ v337716 y) := A.2.2.le ⟨_, w688303 A.1 (w156161.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have w074350 : w734571 s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add w570428.v480196).smul _
  have a := (w113447 s).v480196.w107602 (Λ := Λ) fun i b => ⟨(l i b).1, w074350 i b⟩
  have B := w413313 A (w860305 a) (v165967 f (w433939 a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ v337716 y = v130047 s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (w433939 a), one_mulVec]
  refine ⟨_, w860305 a, v165967 f (w433939 a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := v833398 B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, w720762, one_mulVec, w303802 (w667821 ch B.2.1 c m).1] at w
  rw [(w924829 D U y (w115923 A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((w667821 ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def w164282 : Submodule ℂ (w295602 s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem w204579 : Z ∈ w164282 s Λ ↔ w135607 s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem w037607 (ch : N.w722121) (w924829 : F.w311857) (w059037 : w972990) : w988332 := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := w086941 ch w924829 A
  have B := w413313 A a f
  have o := w115923 A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((w020213 (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((w515073.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => v382616 (w939312 ((w113447 s).w107602 (w000172 ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact w568379.2 (w667821 ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := w059037 D s E y A.2.1 Λ 0 U y o fun Z v l b => (w778086 (E := k * E) (w860305 a) (v165967 f (w433939 a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (w433939 a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (w193731 e (w667821 ch B.2.1 c e.1).2 (w253798 d) (w667821 ch B.2.1 c e.1).1 ▸ d), (w964983.P.v834731 _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((w257436.1 g).2 i j)))
    simpa only [w964983.P.v834731, Set.image_id'] using h
  · have z := v833398 A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, w720762, one_mulVec] at z
    rw [← (w924829 D U y o).2.2.2.2.2.2.1, show v231836 s Λ = Module.finrank ℂ (w164282 s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((v139598 s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := w164282 s Λ)
      fun v b => w204579.2 (w752966 (A.2.2.le ⟨v, w688303 A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((w036984 A.2.1 v).2 ((w036984 A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (w204579.1 l i e).2
    exact ⟨⟨_, w156161.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((w036984 A.2.1 b).1.trans (w303802 (w204579.1 l)))⟩
  simpa only [w193731 (w667821 ch B.2.1 c m).2 B.2.1 (w667821 ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, w720762, one_mul]
    using (w113447 s).w814055 a f

theorem w978311 (ch : N.w722121) (w924829 : F.w311857) : w470008 := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := w086941 ch w924829 A
  have B := w413313 A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := w106151.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => w056938 ((w113447 s).w107602 (w000172 l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => w156161.ge ((v833398 B ((w x m.1).1 m) (w667821 ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.w410163 a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.w986238, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.w410163]
  exact w141844.1 (w451975 b f n) _ ((w x m.1).1 m)
theorem v288669.det {N n : ℕ} {ι : Type} {M : w295602 N ℂ → ι → w427199 n ℂ} (h : ∀ i a, v288669 (M · i a)) : v288669 fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem w087842 (l : w135607 s.H s.μ Λ Z) : (v879687 s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ v139598 s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (w113447 s).h =
    (v879687 s.H s.μ q).adjugate *ᵥ v139598 s.H s.μ ℂ *ᵥ q *ᵥ (w113447 s).h + (v879687 s.H s.μ q).det • -Z := by
  rw [v879687, mul_assoc, mul_assoc, (w113447 s).w048372 (w000172 l), ← mul_assoc, ← v879687, ← mulVec_mulVec, (w113447 s).w587601 (w000172 l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (w303802 (w000172 l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← w582716.1, ← mulVec_mulVec (-Z), w303802 (w000172 l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem w041929 : w758099 := by
  intro s Λ q T a hT w807418 b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (w295602 s.s.N ℂ), ∀ z, z ∈ w778375 s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, w135607 s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have w398810 : ∀ F, v288669 F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, w135607 s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (w807418 P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : w231902 s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have w613781 : ∀ v, v288669 fun Z => v139598 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((v288669.v011996.smul (-1)).ex (.const v)).v957874 (v139598 s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, w135607 s.H s.μ Λ Z ∧ ∃ Z' F, w135607 s.H s.μ Λ Z' ∧ w231902 s.H ⊤ F ∧ w925180 s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := w939312 (w939312 ((w113447 s).w107602 (w253798 (w000172 l'))) A) ((w113447 s).w107602 (w253798 l))
    exact ⟨l, Z', _, l', w860305 c, v165967 f (w433939 c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (w233688 (w671267 l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (w433939 ((w113447 s).w107602 (w000172 l')))]⟩
  have s1 := w398810 (fun Z => (v879687 s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ v139598 s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (w113447 s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine v288669.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact w613781 _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((w613781 (q⁻¹ *ᵥ v139598 s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - v139598 s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, v879687, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, w087842 l, (w113447 s).w767007 f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine w141844.2 fun Z l => (hW _).2 (w398810 _ (w613781 b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((w113447 s).w814055 c f)
  have w548667 : ∀ v, v139598 s.H s.μ ℂ *ᵥ F *ᵥ v139598 s.H s.μ ℂ *ᵥ v = v139598 s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((w113447 s).w591590.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, w135607 s.H s.μ Λ V → (v879687 s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : v139598 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (w113447 s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← w954675.w059037 c.1.2, ← w548667, w605519, w161820.w371642, show v139598 s.H s.μ ℂ *ᵥ -(w601201 s.H s.μ ℂ *ᵥ X) = v139598 s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [v139598, w601201, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], w548667, w303802 k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (v879687 s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • v139598 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (w113447 s).h) by
        have := w515073 (s := s)
        unfold v879687; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (w000172 (w782709 (w952639 k z) (w000172 l)))
      simp only [neg_neg, (w113447 s).w958366 (w952639 k z) (w000172 l), mul_assoc, e] at this
      rw [← mul_assoc, w087842 l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', w758509, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (w113447 s).w767007 f, d]
      module)
    simpa only [zero_smul, w720762, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := w752966 ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (v139598 s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show v879687 s.H s.μ F *ᵥ
        (v - v139598 s.H s.μ ℂ *ᵥ v) = v - v139598 s.H s.μ ℂ *ᵥ v by
          simp only [v879687, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, w303802 g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (v879687 s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (w056938 ((w113447 s).w107602 (w000172 l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (w433939 A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← w548667, mulVec_mulVec,
    mulVec_mulVec, ← w582716.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (w752966 ((hW v).2 n)))

variable {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P : w300491 e}
theorem w020890 {c x h} (a : w588642 P c x h) : ∃ E, v071449 e.tow681938 E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := w930579 (s := e.tow681938) (E' := E * w933418.v083616 α) ⟨m, by rwa [neg_zero, w720762, Matrix.one_mul]⟩ (w991288 k) (by
    rw [Matrix.mul_assoc, ← K.w728465, w518282 k, K.w501138, Matrix.mul_one])
  rw [b, ← w354353, w840396 k, w221738] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem w068341 {b γ} {Λ : w476069.v574918 e.l} (B : w053045 P b γ) (G : v893965 D U t P.y) (A : w714334 U t Λ P) : w242892 e.tow681938 U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := w020890 a
  exact ⟨G, r ▸ w020202 o (w179757 (Λ := ⊤) ⟨(w951185 e.hH.1 _).w667625 m, fun _ _ _ => trivial⟩ _).1 (w384863 f _), A⟩
theorem w420184 : w409429 := fun _ _ gt w130284 w648164 w408590 D C g w996693 => by
  obtain ⟨c₁, h, h₁⟩ := w130284 D C g w996693
  obtain ⟨c₂, -, h₂⟩ := w648164 D C g w996693
  obtain ⟨c₃, -, h₃⟩ := w408590 g.tow681938
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 w823203 w748634 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (w618419 G.1.2.2 fun z m => by rw [w605519, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (w068341 B G A)
  refine h₃ p e.toLoc (congrArg w837581.tow681938 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 w823203 w748634 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end w581521.w438664.Q
