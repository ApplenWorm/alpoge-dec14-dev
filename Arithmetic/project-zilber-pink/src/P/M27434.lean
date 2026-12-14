import P.M97843
import P.M09462
import P.M90223
import P.M02029
import P.M46480

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w775392
open w581521 Matrix Complex w581521.L w581521.Lie w581521.LT.A w399838.w060607 Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : Top.w559729} {M : w290879 r} {U : w508236 n} {x y : w295602 n ℂ} {z : ℂ}

theorem w583709 (b : w524132 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem w020604 (g : w265480 F) (R : ℕ) : A 1 R ≤ F R := (w894628 (by omega) R).trans (g.le R)
theorem w389279 (g : w265480 F) (R : ℕ) : R ≤ F R := (w214441 1 R).trans (w020604 g R)
theorem w567507 (g : w265480 F) (b : w524132 R) (k : ℕ) (h : k ≤ 16384 := by omega) : w857491^[k] R ≤ F R := (w461592 b h).trans (w020604 g R)
theorem up (g : w265480 F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (w389279 g) h R
theorem w858650 {σ K : Type} [CommRing K] {x : σ → K} (h : w734571 R x) (l : R ≤ R') : w734571 R' x := fun i => w758391 (h i) l
theorem w572667 (h : w812906 R L) (l : R ≤ R') : w812906 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem w859732 {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : w123946 R (f x) ↔ w123946 R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem w822039 (σ : w509195) (h : w123946 R z) : w123946 R (σ z) := (w859732 σ.toRingHom σ.injective).2 h
open Polynomial in
theorem w405410 (l : 2 ≤ R) : w123946 R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem v580090 {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : w734571 R u) (h' : w734571 R v) : w123946 (w857491^[8] R) (∑ a, u a * v a) :=
  w430289 (R := w857491^[4] R) (((Finset.card_fin n).trans_le c).trans (w180749 4 R)) fun a _ => w722621 (h a) (h' a) l
theorem w555660 (s : w812906 R L) (h : w734571 R x) : w943200 (w857491^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact v580090 (w583709 s.1) s.2.1 h fun a => w511838 (s.2.2 a i j) (w583709 s.1)
theorem w475068 (s : w812906 R L) (h : w734571 R x) (h' : w734571 R y) : w734571 (w857491^[16] R) (B L x y) := fun i =>
  v580090 (R := w857491^[8] R) ((w583709 s.1).trans (w180749 8 R)) (s.2.1.trans (w180749 8 R)) (w555660 s h i) (w858650 h' (w180749 8 R))
theorem w395834 (s : w812906 R L) {W : Submodule ℂ (w295602 n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | w734571 (w857491^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | w734571 (w857491^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, w858650 a.2 (w761155 (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | w734571 (w857491^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | w734571 (w857491^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact w475068 (w572667 s (w180749 _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem w375192 (c : w661643 M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : w290982 L J E M U)
include P
theorem v250108 : r ≤ n := by
  have t := w881442 P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (w375192 P.w133764.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem w105234 (h : J ∈ w715738 L) (a : x ∈ v015092 U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (v015092 U) := P.gen.1.1
  have w470490 := fun σ i => w259228 σ _ (w329597 P (w706950 i))
  refine v253188 h (w259228 w391106) (fun w a => (gen P (w107538 s s (v337716 J)) (fun σ i => ⟨w470490 σ i,
    mem_comap.2 (by rw [w375690]; exact smul_mem _ _ (w470490 σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ v015092 U, ∀ y, toBilin' (w825663 L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', w532108, ← neg_eq_zero, ← w519622, ← w532108, v365672,
      show B L x u = 0 from (gen P (w107538 s w994386 x) (fun σ i => ⟨w470490 σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := v015092 U ⊓ LinearMap.ker (toBilin' (w825663 L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨w470490 σ i, ?_⟩) c).2
  have := k _ (w259228 σ _ (w329597 P (w073974 (w706950 i) (w582439 i)))) (S σ (P.e i))
  rw [← w474321, (w881442 P).v273172, w768669, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem w178218 (h : J ∈ w715738 L) (σ : w509195) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.w648953 h (w699584 ((w881442 P).e0 i)) (w375690 P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem w861784 (s : w812906 R L) {i : Fin r} (h : w734571 R (P.e i)) : w734571 (w857491^[40] R) (P.f i) := fun k => by
  have t := w881442 P
  have l : ∀ j, 2 ≤ w857491^[j] R := fun j => (w583709 s.1).trans (w180749 j R)
  have c : w734571 R (S w391106 (P.e i)) := fun k => w822039 w391106 (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := w722621 (w722621 (w758391 (w467931 (h j) (h j) (l 0)) (w761155 (l := 32) (by omega) R))
    (w128281 (w475068 (w572667 s (w180749 16 R)) (w475068 s h c) (w858650 h (w180749 16 R)) j)) (l 32)) (w758391 (c k) (w180749 36 R)) (l 36)
  rw [t.w302158, map_smul, map_smul, LinearMap.smul_apply, t.v273172] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.v130047 i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (w123946 _) e).mpr this
omit P

theorem w813715 (g : w265480 F) (h : ∀ R, w733626 F R ≤ G R) (lin : w013658 F) (w833695 : w744042 F) : w785210 G := fun D R J E r M U P s w513829 _ p => by
  have t := w881442 P
  have hp : J ∈ w715738 D.L := connectedComponentIn_subset _ _ w513829
  have w570789 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => w572667 s (up g R 0 k)
  have w302158 : ∀ σ i, w734571 R (S σ (P.e i)) := fun σ i k => w822039 σ ((p.2 i).1 k)
  obtain ⟨k, w456038, w475049⟩ := w395834 s (W := v015092 U) P.gen.1.1
  have w079641 : w857491^[16 * k] R ≤ F^[2] R := ((w369498.iterate _ (w389279 g R)).trans (w325292 (((mul_assoc 4 16 k).ge.trans
    (v904578 (w583709 s.1) (w456038.trans s.2.1))).trans (w567507 g s.1 1)))).trans (w020604 g _)
  have sp : v015092 U ≤ span ℂ {x ∈ v015092 U | w734571 (F^[2] R) x} := (gen P w475049 fun σ i => subset_span
    ⟨w259228 σ _ (w329597 P (w706950 i)), w858650 (w302158 σ i) (w180749 _ R)⟩).trans (span_mono fun _ a => ⟨a.1, w858650 a.2 w079641⟩)
  refine ⟨v250108 P, fun i => ?_, le_trans ((w833695 D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, w858650 a.2 (w570789 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.w085608 i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.w302158 i) k).symm]
    exact w758391 (w722621 (w302158 w391106 i k) (w128281 ((p.2 i).2 k)) (w583709 s.1)) ((w567507 g s.1 4).trans (w570789 1 (by omega)))
  obtain ⟨u, u1, w780697, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ v015092 U | w734571 (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ v015092 U | w734571 (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (w780697.ge (sp (w021289.2 hj)))
  have mv : ∀ w (q : w509195 × Fin r × Fin D.n), (of (fun (q : w509195 × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : w509195 × Fin r × Fin D.n => B D.L (v337716 J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => w758391 (w475068 (sl 2) (u1 a).2 (w858650 (w302158 _ _) (up g R 0 2)) q.2.2) (w567507 g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [w375690 P]
      exact w758391 (w722621 (w722621 (w405410 (w583709 s.1)) (w511838 ((w178218 P hp _ _).trans (Int.ofNat_le.2 (w583709 s.1 (k := 1)))) (w583709 s.1)) (w583709 s.1))
        (w758391 (w302158 _ _ _) (w180749 4 R)) ((w583709 s.1).trans (w180749 4 R))) ((w567507 g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (w105234 P hp (sub_mem (w021289.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (w859732 ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact w758391 (v580090 (w583709 (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => w758391 ((u1 a).2 l) (up g R 2 4))
    ((w567507 g (sl 4).1 8).trans (w570789 5 (by omega)))

theorem w244176 (b : w524132 R) : ∃ E, w296332 E ∧ v785579 R E ∧ ∀ l, w123946 R l → (∀ σ : w509195, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, w123946 R l → (∀ σ : w509195, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | w123946 R l ∧ ∀ σ : w509195, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | w123946 R l ∧ ∀ σ : w509195, star (σ l) = -σ l} := (K.v783589.w397363 R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | w123946 R l ∧ ∀ σ : w509195, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (w405410 (w583709 b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (w822039 σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end w399838.w424436.w775392

namespace w399838.w424436.w775392
open w581521 Matrix Complex w581521.L w581521.Lie w581521.LT w399838.w060607 Module
variable {F G : Sc} {R n : ℕ} {L : w148367 n} {y : w295602 n ℝ} {E : Top.w559729}
def w922584 (F : Sc) : Prop := ∀ R n (M : w427199 n ℂ) (l : ℂ) x, w524132 R → n ≤ R → w943200 R M → x ≠ 0 → M *ᵥ x = l • x → w123946 (F R) l
variable (L y E) in
def w268332 (H : Submodule ℂ (w295602 n ℂ)) (Q : w295602 n ℂ → Prop) : Prop := v337716 y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : w295602 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : w295602 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem w578923 (g : w265480 F) (ln : w013658 F) (ev : w922584 F) (s : w812906 R L) (h : y ∈ w715738 L) {a : w508236 n} (a0 : w496833 R a) (a1 : y ∈ w398963 a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, w296332 E ∧ v785579 (F^[2] R) E ∧ w268332 L y E H (w734571 (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (w512442 n '' a) ↔ ∀ t ∈ a, ad L ℂ (w512442 n t) *ᵥ x = 0 := fun x =>
    (w395428 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((w953561 t ▸ w881880 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← w881880, ← w953561, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (w295602 n ℚ)) (β : w295602 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (w512442 n t) *ᵥ z = β (w512442 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (w512442 n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (w605519 x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (w605519 _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (w729349 t) *ᵥ y = 0 := fun t u => w922871 (W := ⊥) (fun x v => by
    rw [w412362, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => w313531 (x := x) (l := l) h ((w605519 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← w962482] at sk
  have sl := fun k => w572667 s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := w244176 (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [w962482, w108612, ← w801708, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← w127979 σ, ← w275882, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have w537118 : ∀ t, w734571 R t → w943200 (F R) (ad L ℂ (w512442 n t)) := fun t u i =>
    w858650 (w555660 s (fun j => (w859732 (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (w567507 g s.1 8)
  have w582664 : ∀ t ∈ a, w734571 R t → w123946 (F^[2] R) (β (w512442 n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (w537118 t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (w512442 n t) + diagonal fun _ => -β (w512442 n t)) *ᵥ w = 0 ↔ ad L ℂ (w512442 n t) *ᵥ w = β (w512442 n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ w734571 R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (w512442 n q.1) q.2 j + diagonal (fun _ => -β (w512442 n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ w734571 R t}, ad L ℂ (w512442 n t) *ᵥ w = β (w512442 n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : w943200 (F^[3] R) N := fun q j => by
    refine w758391 (w467931 (R := F^[2] R) (w758391 (w537118 _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (w583709 (sl 2).1)) (w567507 g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact w822039 starRingAut (w582664 _ q.1.2.1 q.1.2.2)
    · exact w031921 (w583709 (sl 2).1)
  have w570428 : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (w825297 (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (w582664 _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (w421590 σ d) (w616169 σ ?_))
      rw [w127979]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => w031921 (w583709 (sl 3).1)).1
    fun q => ⟨zero_mem E, w570428 q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, w579066⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨w579066, w392929, w187560⟩, w247127⟩ := Classical.not_imp.1 w579066
  have w850106 : ∀ t ∈ a, ad L ℂ (w512442 n t) *ᵥ w = β (w512442 n t) • w := fun t u => lin _ β w ((mv w).1 w579066) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (w512442 n '' {t | t ∈ a ∧ w734571 R t})).restrictScalars ℚ).comap (w512442 n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, w247127, w187560, w392929, fun x u => ⟨lin _ β w w850106 x u, lin _ (-β) _ (fun t v => (w616169 starRingAut ((w127979 _ t).symm ▸ w850106 t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 w247127 (w850106 t v)))) x u⟩⟩

theorem w090833 (aut : w810138.F.w781405) (p : y ∈ w715738 L) (w051283 : v114827 L) (cm : w296332 E) {H Q} (t : w268332 L y E H Q) :
    ∃ r A, ∃ P : w290982 L y E (r := r) A ⊤, (∀ σ, w301072 A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, w133764, g1, g2, w731638, w969539, w120277⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → w295602 n ℂ)
      (α : Fin r → w295602 n ℂ →ₗ[ℂ] ℂ) (s : Set (w295602 n ℂ)), (w661643 A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, v375591 A v → ∃ y : w295602 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := w797567 L ℂ; letI := la L ℂ
    have := w881889 L ℂ p
    have := Fin.pos_iff_nonempty.1 w051283.1
    exact w181543 (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w w247127 w187560 w392929 w850106 using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (w850106 i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (w850106 i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ w247127 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (w247127 i))
  have w747348 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, w758509, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have w583709 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [w747348, div_self (s0 i), one_smul]
  have w462446 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have w810668 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have w731930 := fun (σ : ℂ ≃+* ℂ) i => w616169 σ (w850106 i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => w648953 p (w421590 σ (w247127 i)) (w731930 σ i)
  have w582664 : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => w969539 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, w133764, fun i => ⟨w247127 i, fun k => ⟨w187560 i k, ?_⟩, w810668 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (w583709 j)).trans (w462446 i j), fun d => (w747348 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ w731930 σ i, fun σ i j => h3 _ (h2 σ _ ((w583709 i).symm ▸ (g1 i).2.2.1 :)) _ ((w583709 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => w395428.2 fun _ => trivial, fun _ _ => w395428.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, w392929⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (w187560 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w247127 i)
    have := div_mem (w452211 (L := L) (w452211 (L := L) (w187560 i) st) (w187560 i) j) (add_mem (w187560 i j) (w187560 i j))
    rw [w810668, mulVec_smul, w583709, w758509, smul_mulVec, w462446, w133764.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [w810668, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ w582664 ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => w988095 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (w275882 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (w810668 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := w313671 aut (w247127 ⟨0, w133764.2⟩) (w187560 _) (W := V) fun σ => by
      rw [← hs, w988095]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((w051283.2 ((V.restrictScalars ℚ).comap (w512442 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change w512442 n (ad L ℚ x *ᵥ z) ∈ V
    rw [w894268]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (w512442 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, w731638 (w512442 n x) v k, by rw [w275882, w127979]; rfl⟩
  · rw [w059037, ← hs j, mulVec_smul]
    exact W.smul_mem _ (w582664 W u v (w731638 _ _ (g1 j).2.1))
  · obtain ⟨z, z0, w617143⟩ := w120277 v k
    obtain ⟨m, m1, w066881⟩ := w648953 p (w421590 σ z0) (w616169 σ (w617143 _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at w066881
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast w066881) ▸ m1

theorem w082964 (aut : w810138.F.w781405) (g : w265480 F) (h : ∀ R, w733626 F R ≤ G R) (ln : w013658 F) (ev : w922584 F) (tor : w804198 F) : w763747 G := fun D R s w051283 => by
  have w570789 : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => w572667 (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, w223984, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ w715738 D.L := connectedComponentIn_subset _ _ w223984.1
  obtain ⟨H, E, cm, sf, t⟩ := w578923 g ln ev (sl 1) p a0 w223984.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans w860166
  obtain ⟨r, M, P, m, q⟩ := w090833 aut p w051283 cm t
  exact ⟨y, w223984.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, w758391 a.2 (w570789 3 (by omega))⟩),
    fun i => ⟨w858650 (q i) (w570789 5 (by omega)), w858650 (w861784 P (sl 5) (q i)) ((w567507 g (sl 5).1 40).trans (w570789 6 (by omega)))⟩⟩, w858650 y2 (w570789 1 (by omega))⟩
end w399838.w424436.w775392
