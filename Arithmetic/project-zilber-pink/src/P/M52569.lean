import P.M17719
import P.M57049
import P.M09199
import P.M70006

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j n : ℕ} {v : v921748 p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, v921748 p → Prop}
theorem w770691 (h : w274932 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : w274932 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem w736680 (h : w274932 P) : w119390 fun p v => P p v.V := w770691 h fun _ _ _ _ a _ => a
theorem w423463 (h : w119390 R) (k : ∀ p v, p.Prime → R p v → R' p v) : w119390 R' := w770691 h fun p _ a _ b l => k p _ a (b l)
theorem w675419 (h : w119390 R) (k : w119390 R') : w119390 fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem w376479 {ι : Type} [Finite ι] {R : ι → ∀ p, v921748 p → Prop} (h : ∀ i, w119390 (R i)) : w119390 fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem w330143 (h : 0 < N) : w119390 fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem w458324 (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  w810138.w527224.w456837.w867645 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem w288929 {c : ℂ} (h : IsAlgebraic ℚ c) : w119390 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine w423463 (w330143 (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (w810138.w557246.w566179 v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, w458324 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem w575378 (h : w119390 R) : v783488 R := ⟨⊥, inferInstance, w423463 h fun _ _ _ a _ => a⟩
theorem w157990 (h : v783488 R) (k : ∀ p v, p.Prime → R p v → R' p v) : v783488 R' :=
  h.imp fun _ a => ⟨a.1, w423463 a.2 fun p v b c s => k p v b (c s)⟩
theorem w531484 (h : v783488 R) (k : v783488 R') : v783488 fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, w423463 (w675419 a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem w373280 (K : w559729) [f : FiniteDimensional ℚ K] : v783488 fun p v => w565168 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : w427199 n ℚ} {A B : w427199 n ℤ}
def w353565 (l : ℕ) (α : w427199 n ℚ) : Prop := ∃ (k : ℕ) (A : w427199 n ℤ), w277309 A = (l : ℚ) ^ k • α
theorem w248248 (A : w427199 n ℤ) : w353565 l (w277309 A) := ⟨0, A, by simp⟩
theorem w338182 {α : w427199 D.n ℚ} (h : w940399 D D (l ^ j) α) : w353565 l α := ⟨j, by simpa using w274327 h⟩
theorem w759140 : Eqv l M α α := ⟨0, 0, by simp⟩
theorem w136838 (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem w104452 (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem w647292 {δ δ' : w427199 n ℚ} (a : w353565 l δ) (b : w353565 l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • w277309 _
    rw [w418333, w418333, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • w277309 A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem w086039 : w277309 (1 : w427199 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w039007 {δ : w427199 n ℚ} (a : w353565 l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [w086039, mul_one] using w647292 a (w248248 1) h
theorem w742393 {δ : w427199 n ℚ} (a : w353565 l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [w086039, one_mul] using w647292 (w248248 1) a h
theorem w196704 (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, w692049.w277309, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem w736449 (h : w217210 M A B) : ∃ W, w277309 A - w277309 B = (M : ℚ) • w277309 W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem w418969 (h : w217210 M A B) : Eqv l M (w277309 A) (w277309 B) := let ⟨W, e⟩ := w736449 h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem w666457 (c : M.Coprime l) (h : Eqv l M (w277309 A) (w277309 B)) : w217210 M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def w704916 (V : ValuationSubring ℂ) (n : ℕ) : Subring (w427199 n ℂ) := V.subtype.mapMatrix.range
theorem w599955 {A : w427199 n ℂ} : A ∈ w704916 V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem w731417 (A : w427199 n ℤ) : v083616 (w277309 A) ∈ w704916 V n := w599955.2 fun i j => by simp
theorem w728465 (A B : w427199 n ℚ) : v083616 (A * B) = v083616 A * v083616 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w642257 (A B : w427199 n ℚ) : v083616 (A - B) = v083616 A - v083616 B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem w501138 : v083616 (1 : w427199 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem w315169 (c : ℕ) (A : w427199 n ℚ) : v083616 ((c : ℚ) • A) = (c : ℂ) • v083616 A := Matrix.ext fun i j => by simp
theorem w693120 {α : w427199 D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : w940399 D D d α) : v083616 α ∈ w704916 v.V D.n := w599955.2 fun i j => by
  obtain ⟨A, e⟩ := w274327 h
  have := (v.V.valuation_le_one_iff _).2 (w599955.1 (w731417 A) i j)
  rwa [e, w315169, Matrix.smul_apply, smul_eq_mul, map_mul, w458324 hp c, one_mul, v.V.valuation_le_one_iff] at this
def w806956 (v : v921748 p) (j : ℕ) (A : w427199 n ℂ) : Prop := ∃ W ∈ w704916 v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : w427199 n ℂ}
theorem w806956.add (h : w806956 v j A) (k : w806956 v j B) : w806956 v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem w806956.v153197 (h : w806956 v j A) (k : B ∈ w704916 v.V n) : w806956 v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem w806956.r (h : w806956 v j A) (k : B ∈ w704916 v.V n) : w806956 v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem w806956.v480196 (h : w806956 v j A) : w806956 v j (-A) := by simpa using h.v153197 (neg_mem (one_mem _))
theorem w806956.v376620 (h : w806956 v j A) (e : B = A) : w806956 v j B := e ▸ h
theorem w431391 : w806956 v j (0 : w427199 n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem w486065 {A B : w427199 n ℤ} (h : w217210 (p ^ j) A B) : w806956 v j (v083616 (w277309 A) - v083616 (w277309 B)) := let ⟨W, e⟩ := w736449 h
  ⟨_, w731417 W, by rw [← w642257, e, w315169, Nat.cast_pow]⟩
end
def w564480 (D : w063846) (x : w295602 D.n ℂ) : Prop := ∀ y ∈ D.X, D.w046811 y *ᵥ x = 0
structure w071842 (D : w063846) (E : w427199 D.n ℂ) : Prop where
  kl : ∀ x, w564480 D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, w940399 D D d α → v083616 α * E = E * v083616 α
def w996845 (v : v921748 p) (E : w427199 D.n ℂ) : Prop := E ∈ w704916 v.V D.n ∧ ∀ (C : D.v410370) σ y y' u j N, C.w180751 σ y y' u → 0 < N → p ^ j ∣ N →
  w806956 v j (v083616 (w277309 (u N)) * E - E * v083616 (w277309 (u N)))
theorem w883293 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : w427199 D.n R} (h : w954675 D.L g) : w954675 D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ w447472 D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ w447472 D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, w895498, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem w074208 {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem v989340 {e : w427199 D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (w986238 : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → w427199 D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • v083616 (w277309 (Z i)) := by
  obtain ⟨k, b, φ, w085426, hb⟩ := w074208 (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 w512847 _ using fun i => w234091.w106430 (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (w085426 i)) (natCast_mem _ _)),
    fun i x => w096662 ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := w986238 fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (w895498 D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [w418333, w418333, w512847, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w512847, w315169, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem w314679 (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (D : w063846) : ∃ E, w071842 D E ∧ w119390 fun _ v => w996845 v E := by
  obtain ⟨e, w140793, al, cm, -⟩ := f670928 D
  obtain ⟨sq, w986238, -⟩ := e2 D e w140793
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have w382967 : ∀ y, r e *ᵥ v337716 y = v337716 (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace w986238 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := w986238
  obtain ⟨k, a, Z, a1, w617143, w020316⟩ := v989340 (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (w986238 x).1.trans (w986238 x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    w423463 (w376479 fun i => w288929 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [w020316]; exact sum_mem fun i _ => w599955.2 fun s t => mul_mem (h i) (w599955.1 (w731417 _) s t)), fun C σ y y' u j N m w314287 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => w128633 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [w063846.w046811, ← w140793.1 y t, ← w382967, ← (w986238 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (w986238 x).2, ← mulVec_mulVec, show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from
      funext fun s => by simp [v337716, Pi.single_apply, apply_ite], w382967, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ v337716 w = 0) (fun y t => by rw [w605519, neg_eq_zero]; exact h y t)
      (by rw [show v337716 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show v337716 (w + w') = v337716 w + v337716 w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show v337716 (c • w) = (c : ℂ) • v337716 w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (w140793.2 _).1
  · obtain ⟨β, -, -, b⟩ := w790773 h
    have := congrArg r (cm (w343542 α) ⟨⟨isUnit_det_of_right_inverse ((w932100 α β).symm.trans (by rw [b]; exact w261683)),
      w883293 (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (w343542 α) = v083616 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, w020316, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (w806956 v j) (fun _ _ => w806956.add) w431391 fun i _ => ((w486065 (w825642 c (w125699
      (w317680 D C σ y y' u m _ (w617143 i) N w314287)))).v153197 (B := a i • 1) (w599955.2 fun s t => mul_mem (h i) (w599955.1 (one_mem _) s t))).v376620 ?_
    rw [w418333, w418333, w728465, w728465, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : w427199 D.n ℂ} (P : w071842 D E) (i : w996845 v E) {α β γ : w427199 D.n ℚ} {A B U : w427199 D.n ℤ}
include P i
theorem w741378 : w932892 v D j α β ↔ w806956 v j ((v083616 α - v083616 β) * E) := by
  rw [← w642257]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (w599955.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => w599955.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, w599955.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem w398216 (h : w822690 v N j α β) : w822690 v N j β α :=
  ⟨w136838 h.1, (w741378 P i).2 (((w741378 P i).1 h.2).v480196.v376620 (by noncomm_ring))⟩
theorem w950208 (h : w822690 v N j α β) (k : w822690 v N j β γ) : w822690 v N j α γ :=
  ⟨w104452 h.1 k.1, (w741378 P i).2 ((((w741378 P i).1 h.2).add ((w741378 P i).1 k.2)).v376620 (by noncomm_ring))⟩
theorem w478941 (h : w217210 (N * p ^ j) A B) : w822690 v N j (w277309 A) (w277309 B) :=
  ⟨w418969 (w825642 (Dvd.intro _ rfl) h), (w741378 P i).2 ((w486065 (w825642 (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem w340137 (U : w427199 D.n ℤ) (h : w822690 v N j α β) : w822690 v N j (w277309 U * α) (w277309 U * β) :=
  ⟨w039007 (w248248 U) h.1, (w741378 P i).2 ((((w741378 P i).1 h.2).v153197 (w731417 U)).v376620 (by rw [w728465, w728465]; noncomm_ring))⟩
theorem w991668 (g : w473129 D.n) (k : g ∈ D.w499190 M) (h : w822690 v N j α β) : w822690 v N j (α * w277309 g.1) (β * w277309 g.1) :=
  ⟨w742393 (w248248 _) h.1, (w741378 P i).2 ((((w741378 P i).1 h.2).r (w731417 g.1)).v376620 (by
    rw [w728465, w728465, ← sub_mul, mul_assoc, P.hk _ _ (w508714 k).choose_spec, mul_assoc]))⟩
theorem w226758 (c : w806956 v j (v083616 (w277309 U) * E - E * v083616 (w277309 U))) (h : w822690 v N j (w277309 A) (w277309 B)) : w822690 v N j (w277309 (A * U)) (w277309 (B * U)) := by
  rw [w418333, w418333]
  exact ⟨w742393 (w248248 _) h.1, (w741378 P i).2 (((((w741378 P i).1 h.2).r (w731417 U)).add (c.v153197 (sub_mem (w731417 A) (w731417 B)))).v376620 (by
    rw [w728465, w728465]; noncomm_ring))⟩
theorem w096414 : w932892 v D 0 (w277309 A) (w277309 B) := (w741378 P i).2 ⟨_, mul_mem (sub_mem (w731417 A) (w731417 B)) i.1, by simp⟩
omit P i
theorem w225101 (c : M ∣ N) (h : w822690 v N j α β) : w822690 v M j α β := ⟨w196704 c h.1, h.2⟩
theorem w721433 {g : w473129 D.n} (h : g ∈ v836415 v D N j) : w822690 v N j (w277309 g.1) (w277309 1) := ⟨w418969 (w751940 h.1), w086039 (n := D.n) ▸ h.2⟩
theorem w808338 {g : w473129 D.n} (c : N.Coprime p) (k : g ∈ D.w499190 M) (h : w822690 v N j (w277309 g.1) (w277309 1)) : g ∈ v836415 v D N j :=
  ⟨w784756 k (w666457 c h.1), w086039 (n := D.n) ▸ h.2⟩

end w581521.w243304.Q
