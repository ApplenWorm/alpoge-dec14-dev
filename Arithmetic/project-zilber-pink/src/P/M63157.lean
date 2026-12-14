import P.M81238
import P.M92333
import P.M96404
import P.M39966
import P.M76441
import P.M12687
import P.M67993

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E.w344946 w581521.Top.U Module
section
variable {A B : Type} [Field A] [Field B] [Algebra A B] {ι κ μ : Type} [Fintype ι]
variable (A) in
theorem w578717 (y : ι → B) : ∃ (κ : Type) (s : Finset κ) (c : κ → B) (φ : κ → B →ₗ[A] A),
    ∀ i, y i = ∑ k ∈ s, c k * algebraMap A B (φ k (y i)) := by
  classical
  have b := Basis.ofVectorSpace A B
  exact ⟨_, Finset.univ.biUnion fun i => (b.repr (y i)).support, b, b.coord, fun i =>
    (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
        (by simp [Algebra.smul_def, mul_comm]))⟩
theorem w791576 (φ : B →ₗ[A] A) (a : A) (x : B) : φ (algebraMap A B a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem w366328 {V : Submodule A (ι → A)} {y : ι → B} :
    y ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A))) ↔ ∀ φ : B →ₗ[A] A, φ ∘ y ∈ V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ V) (funext fun i => ((mul_comm _ _).trans (w791576 φ (x i) 1).symm).trans
        (congrArg φ (mul_one _)))).mp (V.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_zero)).mpr V.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_add _ _)).mpr (V.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft A c)
  · obtain ⟨κ, s, c, φ, e⟩ := w578717 A y
    rw [show y = ∑ k ∈ s, c k • (algebraMap A B ∘ (φ k ∘ y)) from funext fun i => (e i).trans (by simp)]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (φ k), rfl⟩)
theorem w638625 {V : Submodule A (ι → A)} {x : ι → A}
    (h : algebraMap A B ∘ x ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A)))) : x ∈ V := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
  exact (congrArg (· ∈ V) (funext fun i => LinearMap.congr_fun e (x i))).mp (w366328.1 h φ)
theorem w783970 (φ : B →ₗ[A] A) (M : Matrix κ ι A) (y : ι → B) : φ ∘ (M.map (algebraMap A B) *ᵥ y) = M *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mulVec, dotProduct, w791576]
theorem w222755 (φ : B →ₗ[A] A) (M : Matrix κ ι A) (X : Matrix ι μ B) : (M.map (algebraMap A B) * X).map φ = M * X.map φ :=
  Matrix.ext fun i j => by simp [mul_apply, w791576]
theorem w565251 (φ : B →ₗ[A] A) (X : Matrix μ ι B) (M : Matrix ι κ A) : (X * M.map (algebraMap A B)).map φ = X.map φ * M :=
  Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), w791576, mul_comm (φ _)]
end

variable {n m : ℕ} {L : w148367 n} {K : Type} [Field K] {V N I : w579530 n K} {x y a b : w295602 n K} {g ε ε' X : w427199 n K}
theorem w842896 : x ∈ w831843 L V ↔ ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [w605519 b, neg_mem_iff]
theorem w013440 : w831843 L V = ⊤ ↔ ∀ x, ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by simp only [Submodule.eq_top_iff', w842896]
theorem w575394 : Lie.Sub L (w831843 L V) := fun x u y v => w842896.2 fun b w => by
  rw [Lie.w059037, w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (w842896.1 u _ (w842896.1 v b w)) (w842896.1 v _ (w842896.1 u b w))
theorem w202096 (i : ε * ε = ε) : x ∈ LinearMap.range ε.mulVecLin ↔ ε *ᵥ x = x :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mulVecLin_apply, mulVec_mulVec, i], fun e => ⟨x, e⟩⟩
theorem w845727 (c : ε ∈ v325187 L K) (x y : w295602 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [mulVec_mulVec, w327887.1 c, mulVec_mulVec]
theorem w741582 (c : ε ∈ v325187 L K) (x y : w295602 n K) : ad L K (ε *ᵥ x) *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [w112261 c, ← mulVec_mulVec, w845727 c]
theorem w770325 (c : ε ∈ v325187 L K) (i : ε * ε = ε) (h : w415322 L (LinearMap.range ε.mulVecLin)) (z : V ≠ ⊥)
    (l : V ≤ LinearMap.range ε.mulVecLin) (k : ∀ x, ε *ᵥ x ∈ w831843 L V) : V = LinearMap.range ε.mulVecLin :=
  l.antisymm (h.2 ⟨z, w013440.2 fun x b u => by
    have := w842896.1 (k x) b u
    rwa [w741582 c, (w202096 i).1 (l u)] at this⟩ l)
theorem w990904 {S : Set (w427199 n K)} (h : ∀ g ∈ S, ∀ v ∈ V, g *ᵥ v ∈ V) (m : g ∈ Algebra.adjoin K S) : ∀ v ∈ V, g *ᵥ v ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c u
  | add a b _ _ p q => exact fun v u => by rw [add_mulVec]; exact add_mem (p v u) (q v u)
  | mul a b _ _ p q => exact fun v u => by rw [← mulVec_mulVec]; exact p _ (q v u)
theorem w095115 {R S : Type} [CommRing R] [CommRing S] {L' : w148367 m} (f : R →+* S) {P : Matrix (Fin n) (Fin m) R} (l : w949582 L' L P) :
    w949582 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * w447472 L' S (Pi.single i 1) = w447472 L S (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, w600122, w101144] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [w945512, w945512, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
variable [CharZero K]
theorem w263182 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {a b : Type} (A : Matrix a b ℚ) : (w246276 K A).map f = w246276 K' A :=
  Matrix.ext fun _ _ => map_ratCast f _
theorem w055028 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (x : w295602 n ℚ) : f ∘ w972854 K x = w972854 K' x :=
  funext fun _ => map_ratCast f _
theorem w931455 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (c : X ∈ v325187 L K) : X.map f ∈ v325187 L K' := w062211 fun x => by
  rw [← w263182 f, ← Matrix.map_mul, ← Matrix.map_mul, ← w824640, w327887.1 c]
theorem w737563 (h : X ∈ v325187 L K) : X ∈ Submodule.span K (w246276 K '' (v325187 L ℚ : Set (w427199 n ℚ))) := by
  obtain ⟨κ, s, c, φ, e⟩ := w578717 ℚ fun p : Fin n × Fin n => X p.1 p.2
  rw [show X = ∑ k ∈ s, c k • w246276 K (X.map (φ k)) from Matrix.ext fun i j => (e (i, j)).trans (by simp [w246276, Matrix.sum_apply])]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, w327887.2 fun x => ?_, rfl⟩)
  rw [← w565251, ← w222755]
  have := w327887.1 h (w972854 K x)
  rw [w824640] at this
  exact congrArg (·.map (φ k)) this
theorem w406670 {S : Submodule K (w427199 n K)} (k : ∀ ω ∈ v325187 L ℚ, w246276 K ω ∈ S) (h : X ∈ v325187 L K) : X ∈ S :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 k)) (w737563 h)
theorem w949285 (k : ∀ ω ∈ v325187 L ℚ, g * w246276 K ω = w246276 K ω * g) (h : X ∈ v325187 L K) : g * X = X * g :=
  w406670 (S := LinearMap.eqLocus (LinearMap.mulLeft K g) (LinearMap.mulRight K g)) k h
theorem w224272 (k : ∀ ω ∈ v325187 L ℚ, ∀ v ∈ V, w246276 K ω *ᵥ v ∈ V) (h : X ∈ v325187 L K) : ∀ v ∈ V, X *ᵥ v ∈ V :=
  show X ∈ E.w541783.w271790 (V : Set _) V from w406670 k h
theorem w422026 {D : w063846} {U : w508236 D.n} {y : w295602 D.n K} (h : ∀ t ∈ U, ad D.L K (w972854 K t) *ᵥ y = 0) :
    y ∈ Submodule.span K (w972854 K '' (D.w481399 U : Set _)) := w395428.2 fun φ => w860166.2 fun t u => by
  rw [← w783970]
  have := h t u
  rw [w824640] at this
  exact (congrArg (φ ∘ ·) this).trans (funext fun _ => φ.map_zero)
variable {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
include w513829
theorem w314679 (h : w831843 L N = ⊤) : ∃ ε ∈ v325187 L K, ε * ε = ε ∧ LinearMap.range ε.mulVecLin = N := by
  letI := LT.w797567 L K; letI := LT.la L K
  haveI := LT.w881889 L K w513829
  let N' : LieIdeal K (w295602 n K) := ⟨N, fun {x b} u => w013440.1 h x b u⟩
  obtain ⟨M, c⟩ := exists_isCompl N'
  have c' : IsCompl N M.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 c
  let f := N.subtype ∘ₗ N.linearProjOfIsCompl _ c'
  have f1 : ∀ x ∈ N, f x = x := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c' ⟨x, u⟩)
  have f2 : ∀ x ∈ M, f x = 0 := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right c' ⟨x, u⟩)
  have w207706 : ∀ x, f x ∈ N := fun x => Subtype.prop _
  have e : ∀ z, LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' f, w327887.2 fun x => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, e, e, f1 _ (w207706 z)], le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ w207706 z) fun z w => ⟨z, (e z).trans (f1 z w)⟩⟩
  obtain ⟨u, hu, v, w573381, rfl⟩ := Submodule.mem_sup.1 (c'.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f1 u hu, f2 v w573381, f1 _ (w013440.1 h x u hu),
    f2 (ad L K x *ᵥ v) (M.lie_mem (x := x) w573381), add_zero, add_zero]
theorem w828330 [IsAlgClosed K] (c : ε ∈ v325187 L K) (i : ε * ε = ε) (h : w415322 L (LinearMap.range ε.mulVecLin)) (u : X ∈ v325187 L K) :
    ∃ z : K, ε * X = z • ε := by
  have k : ∀ v ∈ LinearMap.range ε.mulVecLin, X.mulVecLin v ∈ LinearMap.range ε.mulVecLin := fun v w => (w202096 i).2 (by
    rw [mulVecLin_apply, mulVec_mulVec, w155052 w513829 c u, ← mulVec_mulVec, (w202096 i).1 w])
  haveI := Submodule.nontrivial_iff_ne_bot.2 h.1.1
  obtain ⟨z, e⟩ := End.exists_eigenvalue (X.mulVecLin.restrict k)
  obtain ⟨v, e1, e2⟩ := e.exists_hasEigenvector
  have w694113 : X *ᵥ v.1 = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 e1)
  have := w770325 (V := LinearMap.range ε.mulVecLin ⊓ End.eigenspace X.mulVecLin z) c i h
    ((Submodule.ne_bot_iff _).2 ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 w694113⟩, fun z => e2 (Subtype.ext z)⟩) inf_le_left fun x =>
      w842896.2 fun b w => ⟨w013440.1 h.1.2 _ b w.1, End.mem_eigenspace_iff.2 (by
        rw [mulVecLin_apply, w845727 u, show X *ᵥ b = z • b from End.mem_eigenspace_iff.1 w.2, mulVec_smul])⟩
  refine ⟨z, ext_iff_mulVec.2 fun y => ?_⟩
  rw [w155052 w513829 c u, ← mulVec_mulVec, smul_mulVec]
  exact End.mem_eigenspace_iff.1 (this.ge ⟨y, rfl⟩).2
theorem w151589 (h : ∀ ε ∈ v325187 L K, ε * ε = ε → w415322 L (LinearMap.range ε.mulVecLin) → ∀ x, ε *ᵥ x ∈ V) : V = ⊤ := by
  let N : w579530 n K := sSup {W | w831843 L W = ⊤ ∧ W ≤ V}
  have n1 : w831843 L N = ⊤ := w013440.2 fun x => (sSup_le (a := N.comap (ad L K x).mulVecLin) fun W w b u =>
    (le_sSup w : W ≤ N) (w013440.1 w.1 x b u))
  obtain ⟨ε, c, i, r⟩ := w314679 w513829 n1
  by_cases z : LinearMap.ker ε.mulVecLin = ⊥
  · exact top_le_iff.1 ((r.symm.trans (LinearMap.ker_eq_bot_iff_range_eq_top.1 z)).ge.trans (sSup_le fun _ w => w.2))
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : w579530 n K => V ≠ ⊥ ∧ w831843 L V = ⊤) _ ⟨z, w013440.2 fun x b
    (u : ε *ᵥ b = 0) => show ε *ᵥ _ = 0 by rw [w845727 c, u, mulVec_zero]⟩
  obtain ⟨ε', c', i', r'⟩ := w314679 w513829 m.1.2
  have : M ≤ N := le_sSup ⟨m.1.2, r' ▸ fun _ ⟨x, e⟩ => e ▸ h ε' c' i' (r' ▸ m) x⟩
  exact absurd (eq_bot_iff.2 fun x u => ((w202096 i).1 (r.ge (this u))).symm.trans (l u)) m.1.1
omit w513829
open Polynomial in
theorem w774401 {D : w063846} {x : w295602 D.n ℝ} (p : x ∈ w715738 D.L) {t : w295602 D.n ℚ} (h : ad D.L ℝ x *ᵥ w729349 t = 0) :
    End.IsSemisimple (toLinAlgEquiv' (ad D.L K (w972854 K t))) := by
  have z : minpoly ℚ (ad D.L ℚ t) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, s, k, d⟩ : ∃ P : ℚ[X], Squarefree P ∧ ∃ k, minpoly ℚ (ad D.L ℚ t) ∣ P ^ k := by
    obtain ⟨P, k, s, -, d⟩ := exists_squarefree_dvd_pow_of_ne_zero z
    exact ⟨P, s, k, d⟩
  have c : ad D.L ℝ x * ad D.L ℝ (w729349 t) = ad D.L ℝ (w729349 t) * ad D.L ℝ x := sub_eq_zero.1 (by rw [← w343292, h, w611040])
  have e : aeval (ad D.L ℚ t) P = 0 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) (w234091.w634216.w313531 p.2 (A := ad D.L ℝ (w729349 t)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, w003932, neg_mul, mul_assoc, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, (Commute.pow_left c 2).eq]) fun μ v u => by
    have u' : (ad D.L ℚ t).map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v := by rw [← u, w691207]; rfl
    have e1 := w234091.w634216.ev u' (P ^ k)
    rw [(minpoly.dvd_iff.1 d :), Matrix.map_zero _ Rat.cast_zero, zero_mulVec, map_pow] at e1
    simp only [Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
    rw [w234091.w634216.ev u' P]
    exact smul_eq_zero.2 ((smul_eq_zero.1 e1.symm).imp_left eq_zero_of_pow_eq_zero))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := P.map (algebraMap ℚ K))
    (PerfectField.separable_iff_squarefree.2 s).map.squarefree ?_
  rw [aeval_algHom_apply, aeval_map_algebraMap, w824640]
  have := aeval_algHom_apply (Algebra.ofId ℚ K).mapMatrix (ad D.L ℚ t) P
  rw [e, map_zero] at this
  exact (congrArg _ this).trans (map_zero _)
theorem w888244 {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {S : Set (End K E)} (s : ∀ f ∈ S, f.IsSemisimple)
    (c : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {f : End K E} (m : f ∈ Submodule.span K S) : f.IsSemisimple := by
  have c1 : ∀ f ∈ Submodule.span K S, ∀ g ∈ Submodule.span K S, Commute f g := fun f u g v =>
    Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K g) (LinearMap.mulLeft K g)) |>.2 (fun f u =>
      Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft K f) (LinearMap.mulRight K f)) |>.2 (c f u) v) u
  induction m using Submodule.span_induction with
  | mem f m => exact s f m
  | zero => exact End.isSemisimple_zero
  | add a b u v p q => exact p.add_of_commute (c1 a u b v) q
  | smul t a _ p => exact End.IsSemisimple_smul t p
theorem w361809 {D : w063846} {x : w295602 D.n ℝ} {𝔱 : w508236 D.n} (p : D.w668408 𝔱 x) (c : D.w481399 𝔱 = 𝔱) {W : w427199 D.n K} (w : Lie.v298013 D.L W)
    {a : w295602 D.n K} (m : W⁻¹ *ᵥ a ∈ Submodule.span K (w972854 K '' (𝔱 : Set _))) : (minpoly K (ad D.L K a)).Separable := by
  have i := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 w.1)
  have s : End.IsSemisimple (toLinAlgEquiv' (ad D.L K (W⁻¹ *ᵥ a))) := by
    generalize W⁻¹ *ᵥ a = b at m
    have := Submodule.apply_mem_span_image_of_mem_span ((toLinAlgEquiv' : w427199 D.n K ≃ₐ[K] _).toLinearMap ∘ₗ w447472 D.L K) m
    refine w888244 ?_ ?_ this
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact w774401 (connectedComponentIn_subset _ _ p.1) (w796401.1 (c.symm ▸ w663332 u : w729349 t ∈ w398963 (D.w481399 𝔱)) x p.2.2)
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩ _ ⟨_, ⟨t', u', rfl⟩, rfl⟩
      have : Commute (ad D.L K (w972854 K t)) (ad D.L K (w972854 K t')) := sub_eq_zero.1 (by
        rw [← w343292, w824640, w172034, w860166.1 (c.ge u') t u, w824640, w611040, w757076])
      exact this.map (toLinAlgEquiv' : w427199 D.n K ≃ₐ[K] _)
  have e := s.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at e
  refine (PerfectField.separable_iff_squarefree.2 e).of_dvd (minpoly.dvd _ _ ?_)
  have : ad D.L K a = MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct w.1.unit) (ad D.L K (W⁻¹ *ᵥ a)) := by
    rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv, IsUnit.unit_spec,
      ← w954675.w819044 w.2 i, mulVec_mulVec, i, one_mulVec]
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end w581521.E7
