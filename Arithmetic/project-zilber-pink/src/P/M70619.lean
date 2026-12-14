import P.M76441

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091
open Matrix Module w581521.L
variable {n m : ℕ} {U U' V : w508236 n}

def w986635 (U : w508236 n) : Submodule w691908 (w295602 n w691908) where
  carrier := {y | ∀ φ : w691908 →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem w780557 : ∃ φ : w691908 →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ w691908 q) = q :=
  ((Algebra.linearMap ℚ w691908).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ w691908).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem w140024 (φ : w691908 →ₗ[ℚ] ℚ) (x : w295602 n ℚ) : φ ∘ w342685 x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ w691908 (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem w610057 (φ : w691908 →ₗ[ℚ] ℚ) (α : w892880 m n ℚ) (y : w295602 n w691908) : φ ∘ (w693447 α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ w691908 (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem v709014 {y z : w295602 n w691908} (h : ∀ φ : w691908 →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem w690374 {x : w295602 n ℚ} : w342685 x ∈ w986635 U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := w780557; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => w140024 φ x ▸ U.smul_mem _ h⟩
theorem w683912 (h : U ≤ V) : w986635 U ≤ w986635 V := fun _ a φ => h (a φ)
theorem w420314 (y : w295602 n w691908) : y ∈ w986635 ⊤ := fun _ => trivial
theorem w936205 {y : w295602 n w691908} (h : y ∈ w986635 ⊥) : y = 0 := v709014 fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem w801715 {y : w295602 n w691908} (a : y ∈ w986635 U) (b : y ∈ w986635 V) : y ∈ w986635 (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem w100415 {α : w892880 m n ℚ} {W : w508236 m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : w295602 n w691908} (a : y ∈ w986635 U) : w693447 α *ᵥ y ∈ w986635 W :=
  fun φ => w610057 φ α y ▸ h _ (a φ)
theorem w239947 {α : w892880 m n ℚ} {y : w295602 n w691908} (h : w693447 α *ᵥ y = 0) (φ : w691908 →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← w610057, h]; exact funext fun _ => φ.map_zero
theorem proj (U : w508236 n) : ∃ P : w427199 n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem w525276 {W : Submodule w691908 (w295602 n w691908)} (h : ∀ x ∈ U, w342685 x ∈ W) : w986635 U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : w693447 P *ᵥ y = y := v709014 fun φ => (w610057 φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← w489010, w016542]
  exact W.smul_mem _ (h _ (p _))
theorem w015175 {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem w265827 {W : w508236 n} (h : ∀ a, w684624 a ∈ U → w684624 a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := w404253 x x
  exact (w015175 p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem v904578 {g : w892880 m n w691908} {W : Submodule w691908 (w295602 m w691908)} (h : ∀ x ∈ U, g *ᵥ w342685 x ∈ W) : ∀ y ∈ w986635 U, g *ᵥ y ∈ W :=
  w525276 (W := W.comap g.mulVecLin) h
theorem mul_le' {g : w892880 m n w691908} {W : Submodule w691908 (w295602 m w691908)} (h : ∀ a, w684624 a ∈ U → g *ᵥ w342685 (w684624 a) ∈ W) :
    ∀ y ∈ w986635 U, g *ᵥ y ∈ W := v904578 (w265827 (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap w342685) h)
theorem w842943 (U : w508236 n) : ∃ (d : ℕ) (Q : w427199 n ℤ), 0 < d ∧ (∀ x ∈ U, w277309 Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - w277309 Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := w106430 (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem w815107 {b : ℕ → w295602 n ℤ} (h : ∀ N, w684624 (b N) ∈ U) : w573381 b ∈ w986635 U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := w842943 U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => w143237 (by rw [w680328, q _ (h N), w342578])
  have := r (φ ∘ w573381 b)
  rwa [w239947 (by rw [← w302944, ← w349372, e, w331823, w342578, map_zero]), sub_zero, w015175 p] at this

variable {u u' : ℕ → w427199 n ℤ} {v : ℕ → w427199 m ℤ}
theorem w304861 (c : w966720 u) : v743419 u U U' ↔ ∀ y ∈ w986635 U, v080706 u *ᵥ y ∈ w986635 U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, w684624 z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [w342578]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← w331823, ← w349372, w048965 e']
    exact w815107 e
  · obtain ⟨d, Q, p', q, r⟩ := w842943 U'
    have t := Nat.mul_pos p' p
    have := (w565763 ((w966720.const Q).mul c) (a := a)).2 (by
      rw [w001372, w302944, ← mulVec_mulVec]; exact w936205 (w100415 q (h _ (w690374.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (w015175 p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (w684624 (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← w680328, mulVec_mulVec]
      simp only [w684624, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (w983224 (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem w150641 (c : w966720 u) (h : ∀ x ∈ U, v080706 u *ᵥ w342685 x ∈ w986635 U') : v743419 u U U' := (w304861 c).2 (v904578 h)
theorem w880908 (c : w966720 u) {a a' : w295602 n ℚ} : w528174 u a a' ↔ v080706 u *ᵥ w342685 a = w342685 a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [w553346 c, e, e', map_smul, map_smul, mulVec_smul, v745273 p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := w404253 a a'
    exact ⟨d, A, A', p, e, e', by rwa [w553346 c, e, e', map_smul, map_smul, mulVec_smul, v745273 p]⟩⟩
theorem w660785 (c : w966720 u) (c' : w966720 v) {A B : w892880 m n ℤ} :
    (∀ N, 0 < N → w217210 N (v N * A) (B * u N)) ↔ v080706 v * w693447 (w277309 A) = w693447 (w277309 B) * v080706 u :=
  (w545402 (c'.mul (.const A)) ((w966720.const B).mul c)).trans (by rw [w001372, w001372, w302944, w302944])
theorem w394899 (c : w966720 u) (c' : w966720 v) {α β : w892880 m n ℚ} : w502244 u v α β ↔ v080706 v * w693447 α = w693447 β * v080706 u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [w660785 c c', w277309, w277309, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, v745273 p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := w106430 α β
    exact ⟨d, A, B, p, e, e', by rwa [w660785 c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, v745273 p]⟩⟩
theorem w665648 (c : w966720 u) (c' : w966720 v) {α β : w892880 m n ℚ} :
    w693517 u v U α β ↔ ∀ y ∈ w986635 U, v080706 v *ᵥ w693447 α *ᵥ y = w693447 β *ᵥ v080706 u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : w892880 m n ℤ), 0 < d → w277309 A = (d : ℚ) • α → w277309 B = (d : ℚ) • β → ∀ y,
      v080706 (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ v080706 v *ᵥ w693447 α *ᵥ y = w693447 β *ᵥ v080706 u *ᵥ y := fun d A B p e e' y => by
    rw [w233433, w001372, w001372, w302944, w302944, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, v745273 p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : w892880 m n ℤ => (c'.mul (.const A)).v121055 ((w966720.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (w565763 (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := w106430 α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (w565763 (w A B)).2 ((k d A B p e e' _).2 (h _ (w690374.2 b))) N q⟩

theorem w774153 {w w' : w427199 n w691908} (e : w * w' = 1) {W : Submodule w691908 (w295602 n w691908)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : w295602 n w691908}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem v037707 {g g' : w427199 n w691908} (e : g * g' = 1) (h : ∀ y ∈ w986635 U, g *ᵥ y ∈ w986635 U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ w986635 U', g' *ᵥ y ∈ w986635 U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : w295602 n ℚ →ₗ[ℚ] w295602 n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, w693447 (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ w986635 U → g' *ᵥ y ∈ w986635 U := fun y c =>
    w774153 (w := w693447 (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * w693447 (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← w700150, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, w035830])
      (fun z d => by rw [← mulVec_mulVec]; exact w100415 b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (w100415 b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (w342685 (T.symm x)) (by rw [w016542, a, w690374]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, w690374] at this
theorem v894845 {g g' : w427199 n w691908} (e : g * g' = 1) (h : ∀ y ∈ w986635 U, g *ᵥ y ∈ w986635 U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (v037707 e h r).2

theorem w895498 {R S : Type} [CommRing R] [CommRing S] (L : w148367 n) (φ : R →+* S) (x : w295602 n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem w418018 (L : w148367 n) (x : w295602 n ℚ) : ad L w691908 (w342685 x) = w693447 (ad L ℚ x) := (w895498 L (algebraMap ℚ w691908) x).symm
theorem w861773 (L : w148367 n) (x : ℕ → w295602 n ℤ) : v080706 (fun N => ad L ℤ (x N)) = ad L w691908 (w573381 x) := by
  rw [w573381, ← w895498, v080706]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem w549512 (L : w148367 n) : w825663 L w691908 = w693447 (w825663 L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ w691908) _).symm
theorem w033987 {L : w148367 n} {L' : w148367 m} {g : w892880 m n w691908}
    (h : ∀ a, g * ad L w691908 (w342685 (w684624 a)) = ad L' w691908 (g *ᵥ w342685 (w684624 a)) * g) (x : w295602 n w691908) : g * ad L w691908 x = ad L' w691908 (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [w489010, w945512] at e
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace w696482
variable {D : w063846} {u u' : ℕ → w427199 D.n ℤ} (w : w696482 D u u')
include w
theorem symm : w696482 D u' u := ⟨fun N N' p d => (w.w555095 N N' p d).symm, fun N p a => (w.w059037 N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : w966720 u := fun N N' p d => (w.w555095 N N' p d).1
theorem i : v080706 u * v080706 u' = 1 := by rw [← w001372, ← w762015]; exact w254000 fun N p => (w.inv N p).2
theorem w136914 (y : w295602 D.n w691908) : v080706 u *ᵥ v080706 u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : w954675 D.L (v080706 u) := w033987 fun a => by
  rw [← w331823, ← w349372, ← w861773, ← w861773, ← w001372, ← w001372]; exact w254000 fun N p => (w.w059037 N p a).1
theorem k (y z : w295602 D.n w691908) : v027078 D (v080706 u *ᵥ y) (v080706 u *ᵥ z) = v027078 D y z := by
  rw [v027078, v027078, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.w825663 w.i]
end w696482

end w581521.w234091
