import P.M93877
import P.M51321

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w581521.L w581521.w476069.w473444 Polynomial
open IsNilpotent (exp)
variable {K : Type} [Field K] [CharZero K]
theorem w412678 {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {H F : A} (h : H * F = F * H - (2 : K) • F) :
    IsNilpotent F := by
  have k : ∀ m : ℕ, H * F ^ m - F ^ m * H = (-2 * m : K) • F ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, eq_add_of_sub_eq ih, add_mul, mul_assoc _ H, h, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      push_cast
      module
  by_contra a
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (-2 * m : K)) (fun i j e => by simpa using e) (fun m => ?_)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (k m), fun e => a ⟨m, e⟩⟩
theorem w292638 {V : Type} [AddCommGroup V] [Module K V] {E F H : Module.End K V} (h1 : ∀ v, E (F v) = F (E v) + H v)
    (h2 : ∀ v, E (H v) = H (E v) - (2 : K) • E v) (h3 : ∀ v, H (F v) = F (H v) - (2 : K) • F v) (n : IsNilpotent F) {W : Set V}
    (w : ∀ v ∈ W, ∀ i : ℕ, H v - (i : K) • v ∈ W ∧ (H v = (i : K) • v → v = 0)) : ∀ v ∈ W, E v = 0 → v = 0 := by
  have a : ∀ (i : ℕ) v, H ((F ^ i) v) = (F ^ i) (H v) - (2 * i : K) • (F ^ i) v := fun i v => by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply, h3, ih, map_sub, map_smul]
      push_cast
      module
  have b : ∀ (i : ℕ) v, E v = 0 → E ((F ^ (i + 1)) v) = (i + 1 : K) • (F ^ i) (H v - (i : K) • v) := fun i v e => by
    induction i with
    | zero => simp [h1, e]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, h1, ih, a]
      simp only [pow_succ', Module.End.mul_apply, map_sub, map_smul]
      push_cast
      module
  have c : ∀ m : ℕ, ∀ v ∈ W, E v = 0 → (F ^ m) v = 0 → v = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ _ e => e
    | succ m ih =>
      refine fun v s e f => (w v s m).2 (sub_eq_zero.1 (ih _ (w v s m).1 (by simp [h2, e]) ?_))
      have := b m v e
      rw [f, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero m)
  obtain ⟨m, hm⟩ := n
  exact fun v s e => c m v s e (by rw [hm]; rfl)
variable {n : ℕ} {L : w148367 n}
omit [CharZero K] in
theorem w225967 (g : w427199 n K) : minpoly K (toLinAlgEquiv' g) = minpoly K g := minpoly.algEquiv_eq toLinAlgEquiv' g
theorem w502580 {g : w427199 n K} : w744042 g ↔ Module.End.IsSemisimple (toLinAlgEquiv' g) :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree (w225967 g ▸ minpoly.aeval _ _),
    fun h => PerfectField.separable_iff_squarefree.2 (w225967 g ▸ h.minpoly_squarefree)⟩
theorem w744042.v728589 {g : w427199 n K} (h : w744042 g) (c : K) {N : w427199 n K} (w110838 : IsNilpotent N) (k : Commute g N) {v : w295602 n K}
    (e : g *ᵥ v - c • v = N *ᵥ v) : g *ᵥ v = c • v :=
  sub_eq_zero.1 (w707046 (D := toLinAlgEquiv' g - algebraMap K _ c) (M := toLinAlgEquiv' N)
    (Module.End.isSemisimple_sub_algebraMap_iff.2 (w502580.1 h)) (w110838.map toLinAlgEquiv')
    ((k.map toLinAlgEquiv').sub_left (Algebra.commutes c _)) (β := v) (by simpa using e) :)
theorem w744042.v224196 {g : w427199 n K} (h : w744042 g) (c : K) {v : w295602 n K} (e : g *ᵥ (g *ᵥ v - c • v) = c • (g *ᵥ v - c • v)) :
    g *ᵥ v = c • v := by
  obtain ⟨q, a, b, d⟩ := w085988 (w502580.1 h) (toLinAlgEquiv' g - algebraMap K (Module.End K (w295602 n K)) c :) fun v e => by
    simpa [mulVec_sub, mulVec_smul] using congrArg (g *ᵥ ·) e
  obtain ⟨w, m, k⟩ := d v
  refine sub_eq_zero.1 (b (g *ᵥ v - c • v) ?_ (by simpa [sub_eq_zero, -map_sub] using e))
  exact (show _ = g *ᵥ v - c • v from k) ▸ q.sub_mem (a w m) (q.smul_mem c m)
theorem w248847 (u : (w825663 L K).det ≠ 0) (h : w295602 n K) : ∃ (s : w295602 n K) (N : w427199 n K), w744042 (ad L K s) ∧ IsNilpotent N ∧
    ad L K h = ad L K s + N ∧ ∀ x, Commute x (ad L K h) → Commute x N := by
  obtain ⟨m, m1, s, -, w066881, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K h))
  obtain ⟨N, rfl⟩ := toLinAlgEquiv'.surjective m
  obtain ⟨S, rfl⟩ := toLinAlgEquiv'.surjective s
  have c : ∀ x, Commute x (ad L K h) → Commute x N := fun x a => toLinAlgEquiv'.injective (by
    rw [map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute m1 (a.map toLinAlgEquiv'))
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq, add_comm] at e
  have n : IsNilpotent N := (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 w066881
  have k : Commute S N := by
    rw [eq_sub_of_add_eq e.symm]
    exact (c _ (Commute.refl _)).sub_left (Commute.refl N)
  have q := (w502580.2 s2).squarefree
  have z := minpoly.aeval K S
  obtain ⟨s, rfl⟩ := v668078 u (δ := S) fun x => by
    have := w707046 (D := w717005 S + w566685 S - w250711 S) (M := w250711 N - (w717005 N + w566685 N)) (β := w447472 L K)
      (Module.End.IsSemisimple.sub_of_commute ((w817061 S S).add_right (w732677 S S)).symm
        (Module.End.IsSemisimple.add_of_commute (w562945 S S) (w372653.w833695 q z) (w915629.w833695 q z)) (w289135.w833695 q z))
      (((w817061 N N).add_right (w732677 N N)).isNilpotent_sub (w289135.v509967 n) ((w562945 N N).isNilpotent_add (w372653.v509967 n) (w915629.v509967 n)))
      ((((w817061 N S).symm.sub_right ((w372653.v473848 k).add_right (w562945 S N))).add_left
        ((w732677 N S).symm.sub_right ((w562945 N S).symm.add_right (w915629.v473848 k)))).sub_left
        ((w289135.v473848 k).sub_right ((w817061 S N).add_right (w732677 S N)))) (LinearMap.ext fun x => by
        have := w343292 (L := L) h x
        rw [e, add_mulVec, w512220] at this
        simp only [LinearMap.sub_apply, LinearMap.add_apply, w807026, w064361, w312133, ← w945512]
        rw [eq_sub_of_add_eq this]
        noncomm_ring)
    have := LinearMap.congr_fun this x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, w807026, w064361, w312133, ← w945512, LinearMap.zero_apply] at this
    exact eq_sub_of_add_eq (sub_eq_zero.1 this)
  exact ⟨s, N, w502580.2 s2, n, e, c⟩
theorem v463385 {A : Type} [Ring A] [Algebra ℚ A] {x y : A} (a : IsNilpotent x) (k : Commute y (exp x)) : Commute y x := by
  obtain ⟨m, hm⟩ := a.isNilpotent_exp_sub_one
  obtain ⟨N, n1, w570428, w074350⟩ := w410350 m (exp x - 1) (by rw [pow_succ, hm, zero_mul])
  have c := w074350 x ((w449977 (Commute.refl x)).sub_right (Commute.one_right x))
  have z := c.neg_left.isNilpotent_add a.neg n1
  obtain ⟨d, d1, d2⟩ := w422105 z
  rw [IsNilpotent.exp_add_of_commute c.neg_left a.neg n1, w570428, add_sub_cancel, IsNilpotent.exp_neg_mul_exp_self a, add_assoc,
    left_eq_add, mul_assoc, ← mul_one_add, ((d2 _ (Commute.refl _)).isNilpotent_mul_right z).isUnit_one_add.mul_left_eq_zero,
    neg_add_eq_zero] at d1
  exact d1 ▸ w074350 y (k.sub_right (Commute.one_right y))
theorem w658816 {S : w427199 n K} (h : ∀ v, (∀ i : ℤ, ∃ w, v = S *ᵥ w - (i : K) • w) → v = 0) :
    ∃ s : Finset ℤ, aeval S (∏ i ∈ s, (X - C i : ℤ[X])) = 0 := by
  classical
  have f := (Module.End.finite_hasEigenvalue (toLinAlgEquiv' S)).preimage (f := Int.cast) Int.cast_injective.injOn
  refine ⟨f.toFinset, mulVec_injective (funext fun v => (h _ fun i => ?_).trans (zero_mulVec v).symm)⟩
  by_cases m : i ∈ f.toFinset
  · refine ⟨aeval S (∏ j ∈ f.toFinset.erase i, (X - C j : ℤ[X])) *ᵥ v, ?_⟩
    rw [← Finset.mul_prod_erase _ _ m, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  · obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
      (toLinAlgEquiv' S - algebraMap K (Module.End K (w295602 n K)) i :)).2 fun w e => by_contra fun z => m (f.mem_toFinset.2
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 e), z⟩))) _
    exact ⟨w, e.symm⟩
theorem w967421 (u : (w825663 L ℚ).det ≠ 0) : (w825663 L K).det ≠ 0 := by
  rw [show w825663 L K = (Rat.castHom K).mapMatrix (w825663 L ℚ) from Matrix.ext fun i j => by simp [w825663], ← RingHom.map_det]
  exact (_root_.map_ne_zero _).2 u
theorem w642910 (u : (w825663 L ℚ).det ≠ 0) {g : w427199 n K} (a : Lie.v298013 L g) : ∃ (s : w427199 n K) (e h : w295602 n K),
    (∃ t : Finset ℤ, aeval (ad L K h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) ∧ ad L K h *ᵥ e = (2 : K) • e ∧ IsNilpotent (ad L K e) ∧
    g = s * exp (ad L K e) ∧ Commute s (ad L K h) ∧ Commute s (ad L K e) ∧ (e = 0 → w744042 g) ∧
    (∀ x, Commute x g → Commute x (ad L K e)) ∧
    ∀ x (k : ℤ), k < 0 → Commute x (ad L K e) → ad L K h * x - x * ad L K h = (k : K) • x → x = 0 := by
  obtain ⟨s, e, h, f, s1, s2, w624511, w110838, e1, e2, w694113, w747348, w583709, w462446⟩ := w476069.w473444.w290912 _ L K u g a
  obtain ⟨h', N, t1, t2, w823203, w748634⟩ := w248847 (w967421 u) h
  simp only [Lie.w059037] at w747348 w583709 w462446
  have cN : Commute (ad L K h') N := by
    rw [eq_sub_of_add_eq w823203.symm]
    exact (w748634 _ (Commute.refl _)).sub_left (Commute.refl N)
  have sq : ∀ (c : K) v, ad L K h *ᵥ v = c • v → ad L K h' *ᵥ v = c • v := fun c v e => t1.v728589 c t2.neg cN.neg_right (by
    rw [← e, w823203, add_mulVec, neg_mulVec, sub_add_cancel_left])
  have r1 : ad L K e * ad L K f = ad L K f * ad L K e + ad L K h := by rw [← w747348, w343292, add_sub_cancel]
  have r2 : ∀ {h}, ad L K h *ᵥ e = (2 : K) • e → ad L K e * ad L K h = ad L K h * ad L K e - (2 : K) • ad L K e := fun b => by
    rw [← w758509, ← b, w343292, sub_sub_cancel]
  have w080042 : ad L K h * ad L K f = ad L K f * ad L K h - (2 : K) • ad L K f := by
    rw [← w758509, sub_eq_add_neg, ← w846479, ← w462446, w343292, add_sub_cancel]
  have cs : ∀ {x}, s *ᵥ x = x → Commute s (ad L K x) := fun {x} b => (s1.2 x).trans (by rw [b])
  have ch : Commute s (ad L K h) := cs (by rw [← w747348, w954675.w059037 s1.2, e2, w694113])
  have cH : Commute (ad L K h') (ad L K h) := w823203 ▸ (Commute.refl _).add_right cN
  refine ⟨s, e, h', w658816 fun v w => ?_, sq _ _ w583709, w110838, e1, ?_, cs e2, fun z => ?_, fun x c => v463385 w110838 ?_, fun x k w450000 c d => ?_⟩
  · let W := {v | ∀ i : ℤ, ∃ w, v = ad L K h' *ᵥ w - (i : K) • w}
    have p := w292638 (W := W) (E := toLin' (ad L K e)) (F := toLin' (ad L K f)) (H := toLin' (ad L K h))
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r1, add_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r2 w583709, sub_mulVec, smul_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, w080042, sub_mulVec, smul_mulVec]) ((w412678 w080042).map toLinAlgEquiv')
      fun v m i => ⟨fun j => (m j).elim fun w b => ⟨ad L K h *ᵥ w - (i : K) • w, by
        simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, cH.eq]
        module⟩, fun b => by
        obtain ⟨w, rfl⟩ := m i
        exact sub_eq_zero.2 (t1.v224196 _ (by simpa using sq _ _ b))⟩
    obtain ⟨m, hm⟩ := w110838
    suffices ∀ m : ℕ, ∀ v ∈ W, ad L K e ^ m *ᵥ v = 0 → v = 0 from this m v w (by rw [hm, zero_mulVec])
    intro m
    induction m with
    | zero => exact fun v _ b => by simpa using b
    | succ m ih =>
      refine fun v w b => p v w (ih _ (fun i => (w (i - 2)).elim fun w b => ⟨ad L K e *ᵥ w, ?_⟩)
        (by rwa [toLin'_apply, mulVec_mulVec, ← pow_succ]))
      simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, r2 (sq _ _ w583709), sub_mulVec, smul_mulVec]
      push_cast
      module
  · rw [eq_sub_of_add_eq w823203.symm]
    exact ch.sub_right (w748634 s ch)
  · rw [e1, z, w611040, IsNilpotent.exp_zero, mul_one]
    exact w502580.2 s2
  · obtain ⟨s, rfl⟩ := s1.1
    rw [← Units.inv_mul_eq_iff_eq_mul] at e1
    exact e1 ▸ (Algebra.commute_of_mem_adjoin_singleton_of_commute w624511 c).units_inv_right.mul_right c
  · let A : w427199 n K → Module.End K (w427199 n K) := fun y => LinearMap.mulLeft K y - LinearMap.mulRight K y
    have A1 : ∀ y z, A y z = y * z - z * y := fun _ _ => rfl
    have w964983 : ∀ {y}, IsNilpotent y → IsNilpotent (A y) := fun {y} b => (LinearMap.commute_mulLeft_right y y).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K y).2 b) ((LinearMap.isNilpotent_mulRight_iff K y).2 b)
    have A2 : ∀ {a b c : w427199 n K}, a * b = b * a + c → ∀ v, A a (A b v) = A b (A a v) + A c v := fun {a b c} r v => by
      simp only [A1, eq_sub_of_add_eq' r.symm]
      noncomm_ring
    have w800264 : ∀ {a b c : w427199 n K}, a * b = b * a - (2 : K) • c → ∀ v, A a (A b v) = A b (A a v) - (2 : K) • A c v :=
      fun {a b c} r v => by
        rw [A2 (r.trans (sub_eq_add_neg _ _)), A1 (-_), A1 c, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
    refine w292638 (W := {x | A (ad L K h') x = (k : K) • x}) (A2 r1) (w800264 (r2 w583709)) (w800264 w080042) (w964983 (w412678 w080042))
      (fun v (m : _ = _) i => ⟨?_, fun b => ?_⟩) x d (sub_eq_zero.2 c.eq.symm)
    · show _ = _
      rw [map_sub, A2 (c := 0) (cH.eq.trans (add_zero _).symm), m, map_smul, map_smul, m, A1 0]
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      module
    · have := w707046 (D := algebraMap K _ ((i : K) - k)) (M := A N) (β := v) (Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id) (w964983 t2)
        (Algebra.commutes _ _) (by
          rw [Module.algebraMap_end_apply, sub_smul, ← b, ← m, w823203, A1, A1, A1]
          noncomm_ring)
      exact (smul_eq_zero.1 (show ((i : K) - k) • v = 0 from this)).resolve_left (sub_ne_zero.2 fun z => by
        have : (i : ℤ) = k := by exact_mod_cast z
        omega)

end w581521.w380013
