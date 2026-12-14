import P.M92253
import P.M91580
import P.M24816
import P.M64728
import P.M53171
import P.M37336

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w474512
open Matrix Module w581521.L w581521.w234091 w581521.w234091.w763171 w581521.Top.w782741 Submodule
open w933418 (w014786 w524132)

theorem w774360 (lv : F.w249175) (w497427 : F.w973823) (w485162 : F.w814132) (c2 : F.w171972) (sp : w234091.w792789) (ch : v568754.w832119) : w908667 := fun D d α Λ h l a b => by
  obtain ⟨U, c, u1, w780697⟩ := (sp D).1
  have := (ch D).2.2.1.completeSpace_coe
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  obtain ⟨⟨γ, g⟩, y, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun γ : Λ => {x : D.X | w343542 (α - w430843 γ.1) *ᵥ x.1 = 0})
    (fun γ => isClosed_eq (continuous_const.matrix_mulVec continuous_subtype_val) continuous_const)
    (Set.eq_univ_of_forall fun x => let ⟨γ, g, e⟩ := b x x.2; Set.mem_iUnion.2 ⟨⟨γ, g⟩, show w343542 (α - w430843 γ) *ᵥ x.1 = 0 by
      rw [show w343542 (α - w430843 γ) = w343542 α - w343542 (w430843 γ) from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mulVec, v286093.w555126]
      exact sub_eq_zero.2 e⟩)
  obtain ⟨_, s, ⟨O, o, rfl⟩, m⟩ := mem_interior.1 m
  have w109143 := (((lv D 3).1 γ).1 (l g)).1
  have k : ∀ x ∈ D.X, x ∈ O → x ∈ w398963 ((⊥ : w508236 D.n).comap (α - w430843 γ).mulVecLin) := fun x p q =>
    w034229.2 ((show w343542 (α - w430843 γ) *ᵥ x = 0 from s (a := ⟨x, p⟩) q) ▸ zero_mem _)
  have i : ∀ x, x ∈ (⊥ : w508236 D.n).comap (α - w430843 γ).mulVecLin ↔ α *ᵥ x = w430843 γ *ᵥ x := fun x => by simp [sub_eq_zero]
  have n := w115923 ⟨y.2, fun x p x' q => (i _).2 (by
    rw [w954675.w059037 h.2.1.1, w954675.w059037 ((lv D 3).2 γ w109143).2.2.1, (i x).1 p, (i x').1 q]), k y y.2 m⟩
  obtain ⟨t, w223984, -⟩ := w780697 y y.2
  obtain ⟨_, rfl, w⟩ := (w497427 D U y t.1).2.2 O {_} o m (Set.finite_singleton _) (fun _ e => ⟨_, _, n, e⟩) fun x p =>
    ⟨_, rfl, p.2.1, sub_mem (k x p.2.1 p.1) (k y y.2 m)⟩
  have e : D.v460018 U y = D.X := Set.sep_eq_self_iff_mem_true.2 fun x p => sub_mem (w780697 x p).2.1 w223984
  exact ⟨γ, g, ext_iff_mulVec.2 fun x => (i x).1 (sup_le (((w485162 D U y).2 t).2.2 _ _ n w) (fun z p => (i z).2
    ((a z ((u1 z).1 p)).trans ((c2 D U y γ (l g) t (e.symm ▸ w109143.2)).2 z p).symm)) (c.sup_eq_top.ge trivial))⟩

theorem v509967 {n : ℕ} {X H : w427199 n ℚ} (h : X * H - H * X = X) : IsNilpotent X := by_contra fun z =>
  Module.Finite.not_linearIndependent_of_infinite _ (End.eigenvectors_linearIndependent'
    (LinearMap.mulRight ℚ H - LinearMap.mulLeft ℚ H) (fun k : ℕ => (k : ℚ)) Nat.cast_injective (X ^ ·) fun k =>
      ⟨End.mem_eigenspace_iff.2 (show X ^ k * H - H * X ^ k = _ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← ih]
          linear_combination (norm := noncomm_ring) X ^ k * h), fun e => z ⟨k, e⟩⟩)
theorem w616773 (D : w063846) {x} (h : IsNilpotent (ad D.L ℚ x)) : ∃ y, ad D.L ℚ x *ᵥ y = x := by_contra fun z => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad D.L ℚ x).mulVecLin) z inferInstance
  have d := w084195 (R := ℚ) D.mem
  obtain ⟨w, e⟩ : ∃ w, ∀ y, w ⬝ᵥ w825663 D.L ℚ *ᵥ y = f y := ⟨(fun i => f (Pi.single i 1)) ᵥ* (w825663 D.L ℚ)⁻¹, fun y => by
    rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, f.pi_apply_eq_sum_univ y]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (y i * f ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm]))⟩
  have c : ad D.L ℚ x *ᵥ w = 0 := eq_zero_of_mulVec_eq_zero d (funext fun i => by
    have := w519622 (L := D.L) x w (Pi.single i 1)
    rwa [e, show f (ad D.L ℚ x *ᵥ Pi.single i 1) = 0 from f2.le ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩, neg_zero, w198395,
      single_one_dotProduct] at this)
  have := w343292 (L := D.L) x w
  rw [c, w611040, eq_comm, sub_eq_zero] at this
  exact f1 (by rw [← e, w891079, (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left this.symm h)).eq_zero])

theorem w451419 (w924829 : F.w311857) (w485162 : F.w814132) (sp : w234091.w792789) : w329620 := fun D c 𝔱 U b r => by
  have t := r.1
  have w116464 := ((w485162 D U c).2 t).2.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := w852375 w924829 sp t.1 w116464
  have iq := LinearMap.ker_eq_bot.1 (w544209 inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := w075682 hom ℝ
  have hq := w075682 hom ℚ
  have w094317 := w352397 la
  have w337609 := w891840 φ
  rw [← w337609] at z hr
  refine ⟨D₁, 𝔱.comap (φ.map Int.cast).mulVecLin, φ, c - φ.map Int.cast *ᵥ D₁.y₀, ?_⟩
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → v169275.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.w925012 D₁ D α (c - w343542 α *ᵥ D₁.y₀) ∧
      D.v460018 U c = (w343542 α *ᵥ · + (c - w343542 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨w456038, w475049, w303567, w824431⟩ := k _ rfl
    ⟨⟨w456038, b, r⟩, ⟨w337609 ▸ w475049, inj, la⟩, ⟨(add_sub_cancel _ _).symm, w337609 ▸ w303567⟩, w824431⟩
  intro α eα
  simp only [← eα] at iq hq hr w094317 z
  clear eα w337609 la hom inj φ
  have w059037 : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ w343542 α *ᵥ v = w343542 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [w550753, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have w484899 : ∀ x, x ∈ w398963 U ↔ ∃ z, w343542 α *ᵥ z = x := fun x => by
    rw [w094317, w211200]; exact exists_congr fun z => and_iff_right w889875
  have w072722 : w287700 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨w013440 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => w059037 x x', by rw [← w506176, e]⟩⟩
    refine (map_injective_of_injective iq ((w094317.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, w059037 x x'⟩
    · obtain ⟨v, rfl⟩ := (w484899 w).1 c.1
      rw [← neg_mem_iff, ← w769347 t.1.1 c.2, e, e, w211200]
      exact ⟨_, b ⟨w889875, _, rfl⟩, rfl⟩
  have w130284 : D.w481399 𝔱 = 𝔱 := Submodule.ext fun a => w860166.trans
    ((forall₂_congr fun x _ => by rw [w605519, neg_eq_zero]).trans (b.2.1 a).symm)
  have w410407 : ∀ y ∈ w398963 𝔱, ∀ a ∈ w398963 U, y - a ∈ w398963 (D.w481399 U) → a ∈ w398963 𝔱 := fun y p a q o => w130284 ▸ w796401.2 fun s w => by
    have n := w359305 (L := D.L) (W := w398963 U) (fun x a x' b => w663332 (r.2.1 x a x' b)) s w
    refine w304827 sp t.1 w116464 (n a q) (w796401.2 fun u m => ?_)
    have := v511422 (L := D.L) s u (y - a)
    rwa [w796401.1 o u m, w796401.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, w796401.1 (w130284.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have w223984 := w410407 c b.1.2.2 _ ((w484899 _).2 ⟨_, rfl⟩) (w796401.2 fun u m => by
    obtain ⟨v, rfl⟩ := (w484899 u).1 m
    rw [w605519, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, w094317, Submodule.map_top]
  have fr := fun V : w508236 D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : w014786 D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨w072722.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← w094317, r.2.2.1],
    fun x _ n => (w616773 D₁ n).elim fun y q => iq ((r.2.2.2 _ (w094317.ge ⟨x, trivial, rfl⟩) (v509967 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← w343292, ← w059037, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, w343542 α *ᵥ x + (c - w343542 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (w966180 _ _ _ _ _ _ w072722 x ⟨p, w889875⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from w059037 x x' ▸ b.1.2.1 _ p _ q, w034229.2 w223984⟩, fun a => ⟨fun p x q =>
    iq ((w059037 a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 w889875)⟩, r1⟩, ⟨hq, ⟨z, Top.U.w791781.2 fun φ ψ =>
        have := w990276.1 (sub_mem b.1.2.2 w223984); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (w484899 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, w780697⟩ := w582146 U (fun w => v286093.w458269 t.1) s
    have o : s - u ∈ D.w481399 U := w860166.2 fun x m => v286093.w458269 t.1 (by
      rw [mulVec_sub, w605519]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [w519622, w780697 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, w619814.1 (w410407 _ (w663332 w) _ (w663332 u1)
      ((congrArg (· ∈ w398963 (D.w481399 U)) (funext fun _ => Rat.cast_sub _ _)).mp (w663332 o)))⟩
    have := w860166.1 o _ (w094317.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← w059037, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show w729349 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (w564908 D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (w484899 Y).1 a
    refine ⟨_, w421469 Y x0, ?_⟩
    have := w477719 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := w343542 α) (A' := ad D.L ℝ (w343542 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [w605519, w605519 (w343542 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end w581521.w243304.w474512
