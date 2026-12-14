import P.M12611
import P.M95768
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w399838.F.w226393
open w581521 w581521.L w581521.w063846 Matrix Module IntermediateField
open w810138 (w478944)
open w234091.w566471 (w772619)

theorem w136935 {D : w063846} {P s : w473129 D.n} {c : ℝ} {y} (a : w323984 D.L D.y₀ s) (h : D.v035323 P c y) : D.v035323 (s * P) c (v089970 s y) := by
  have e : (w656176 ℝ s)ᵀ * D.w569409 (v089970 s y) * w656176 ℝ s = D.w569409 y := by
    have : ad D.L ℝ (v089970 s y) * w656176 ℝ s = w656176 ℝ s * ad D.L ℝ y := (w787498 a y).symm
    rw [w569409, w569409, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (w656176 ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (w656176 ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, w924887 a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change w810138.w654877 c ((w656176 ℝ (s * P))ᵀ * _ * w656176 ℝ (s * P)) χ
  rw [w283727, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem w109223 (lv : w581521.F.w249175) {D : w063846} {M M' : ℕ} {PP T : Finset (w473129 D.n)} {c : ℝ} (h : w889363 D M' PP c)
    (t : ∀ γ ∈ D.w499190 M', ∃ s ∈ T, s * γ ∈ D.w499190 M) : w889363 D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (w234091.w912113 (one_dvd _) v) (inv_mem (w234091.w912113 (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, v286093.w963817 s γ y ▸ w136935 (((lv D 1).1 s).1 this).1 r⟩
theorem w526900 (lv : w581521.F.w249175) (red : w883958) (idx : v568754.w950072) : w958894 := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.w499190 1 ⧸ (D.w499190 M).subgroupOf (D.w499190 1))
  exact ⟨c, _, c0, w109223 lv (T := Finset.univ.image fun q : D.w499190 1 ⧸ (D.w499190 M).subgroupOf (D.w499190 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.w499190 1 := ⟨γ, w234091.w912113 (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.w499190 M).subgroupOf (D.w499190 1)) δ))) :)⟩⟩

theorem w690429 {κ : Type} {d : ℕ} {x : κ → ℂ} : w810138.F.w047238 ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem w407430 (f1 : w230523.w459039) {D : w063846} (C : D.v410370) {M d : ℕ} (M0 : 0 < M) (w654583 : 3 ∣ M) {p} (m : p ∈ D.X) (h : w810138.F.w047238 ⊥ d (C.θ M p)) :
    w810138.F.w047238 ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := w690429.1 h
  obtain ⟨B, z⟩ := C.base M M0 w654583
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 w654583 (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, w271445⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace w271445 : C.θ M p j ≠ 0 := w271445
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 w271445) w271445),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ w271445])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((w772619 ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (w772619 ((B'.sep p m y m').2 ⟨γ, w234091.w912113 w654583 g, e'⟩) i.1 i.2)))
  exact w690429.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem w494956 (f1 : w230523.w459039) (t0 : w460991) {D : w063846} (C : D.v410370) {M c k e b : ℕ} (M0 : 0 < M) (w654583 : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, w810138.F.w047238 ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.w146679 (D.w245002 p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : w260641 D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (w407430 f1 C M0 w654583 m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 w654583 (C.base M M0 w654583).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem w320957 (f1 : w230523.w459039) (t0 : w460991) : w894720 := fun S w040329 D _ M0 w654583 =>
  let ⟨_, _, h⟩ := w040329 D
  ⟨_, fun _ => w494956 f1 t0 (S.C D) M0 w654583 h le_rfl⟩

end w399838.F.w226393
