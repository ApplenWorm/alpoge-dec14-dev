import P.M09712

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {N V Q : Submodule K (w295602 n K)} {z : w295602 n K}

theorem w498814 : w111890 L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem w097356 (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (w111890 L N)^[k] V, ad L K x *ᵥ v ∈ (w111890 L N)^[k + 1] V :=
  w498814.1 (Function.iterate_succ_apply' _ k V).ge
theorem w530081 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (w111890 L N)^[k] V, ad L K z *ᵥ v ∈ (w111890 L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (w498814 (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (v511422 z x w)).mpr (add_mem (w097356 k _ (h x a) w b) (w097356 k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem w142468 (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (w111890 L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => w498814.2 fun x a v b => w498814.1 le_rfl x a v (l b)) (w498814.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem w881880 (φ : R →ₗ[K] K) (A : w427199 n K) (w : w295602 n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem w010515 (x : w295602 n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem w418514 {y : w295602 n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (w295602 n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
include w513829
theorem w701478 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ w825663 L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (w010515 z)).mp (w300158 _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (w295602 n K)))).map (w447472 L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, w343292 _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, w010515]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, w247127, w187560⟩ := w974511 w513829 y
  rw [← w247127]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((w198395 _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← w881880, show w825663 L R = (w825663 L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [w825663]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [w605519, neg_mem_iff, ← w881880, ← w010515, w605519, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (w084195 (R := R) w513829).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((w187560 _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((w198395 u v).trans (w891079 v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact w418514 (neg_mem v1) φ

theorem w090213 {m : ℕ} (e : (w111890 L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ w825663 L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ w825663 L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : w295602 n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := K) w513829
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (w295602 n K), (∀ k : ℕ, G (k + 1) = (w111890 L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((w111890 L N)^[k] N) :=
    ⟨fun j => if 0 < j then (w111890 L N)^[(j - 1).toNat] N else o ((w111890 L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have w731638 : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((w111890 L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have w969539 : ∀ k : ℕ, G (k + 1 + 1) = (w111890 L N)^[k + 1] N := fun k => g1 (k + 1)
  have w120277 : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(w969539 k).trans ((congrArg o (g2 (k + 1))).trans (w538570 _)).symm, w120277.trans ((congrArg o (g2 0)).trans (w538570 _)).symm,
      (w731638 k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have w464246 := w142468 fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [w969539, g1]
      exact w464246 k.le_succ
    · rw [w120277, g2]
      exact fun z a => (w802905 _ z).2 fun x b => h x b z a
    · rw [w731638, g2]
      exact fun z a => (w802905 _ z).2 fun x b => (w802905 _ z).1 a x (w464246 k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [w969539, g1]
      exact w097356 k x a
    · rw [w120277, g2]
      exact fun z b => w605519 x z ▸ neg_mem (h' z ((w802905 _ z).1 b) x a)
    · rw [w731638, g2]
      exact fun z b => (w802905 _ _).2 fun v c => neg_eq_zero.1 ((w519622 x v z).symm.trans ((w802905 _ z).1 b _ (w097356 k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (w111890 L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [w605519, neg_mem_iff]
      refine (w498814 (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, w605519, neg_mem_iff, eq_sub_of_add_eq (v511422 x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (w802905 _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := w724978 w513829 G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact w605519 x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, w802905]
    intro u v
    rw [← neg_eq_zero, ← w519622, w605519, neg_dotProduct, neg_eq_zero]
    exact (w802905 _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((w802905 _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit w513829
theorem w562367 : Lie.w410146 := by
  rintro n L K _ _ ⟨J, w513829⟩ U s - u
  obtain ⟨N, ⟨n1, w570428, w074350, w809400⟩, w382937⟩ := (wellFounded_gt (α := Submodule K (w295602 n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.v298013 L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
  obtain ⟨m, e⟩ := w459507 w570428 w074350
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := K) w513829
  obtain ⟨Q, w087246, w105579⟩ := w354120 L N
  have l1 : N ≤ Q := fun x a => (w105579 x).2 (w570428 x a)
  have w079641 : N ≤ o Q := fun x a => (w802905 _ x).2 fun z b => (w891079 _ _).trans (w961110 (fun k => (w111890 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact w530081 ((w105579 z).1 b) (fun _ _ => Submodule.mem_top) _ _ (w097356 k x a v c))
  have w166225 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (w802905 _ _).2 fun w c =>
    neg_eq_zero.1 ((w519622 z w x).symm.trans ((w802905 _ x).1 b _ (w087246 z a w c)))
  have w285968 : Q ⊓ o Q = N := ((le_inf l1 w079641).eq_of_not_lt (w382937 _ ⟨n1.trans (le_inf l1 w079641), fun x a z b =>
    ⟨w087246 x a.1 z b.1, w166225 x a.1 z b.2⟩, fun x a => w701478 w513829 ((w105579 x).1 a.1) fun w c => (w802905 _ x).1 a.2 w ((w105579 w).2 c),
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (w295602 n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have w456038 := k Q fun z c => (w105579 _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (w809400 g a b).ge t
        exact (w809400 g a b).le ⟨_, (w105579 z).1 c x' t', w954675.w059037 a.2 z x'⟩
      rw [Submodule.map_inf _ i, w456038, k _ fun x c => (w802905 _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := w456038.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w954675.w825663 a.2 e']
      exact (w802905 _ x).1 c z' t'⟩)).symm
  have w924829 : ∀ k, (w111890 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => w285968.le ⟨(w105579 v).2 fun x b => w605519 v x ▸ neg_mem (c (w097356 k x b v a)),
        w142468 (fun x b => w166225 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := w090213 w513829 (e N) (fun x a z b => (w802905 _ z).1 (w079641 b) x (l1 a)) fun z c =>
    (w105579 z).1 ((w538570 Q).le ((w802905 _ z).2 fun x a => c x (w924829 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ w809400 g a b⟩

end w581521.L
