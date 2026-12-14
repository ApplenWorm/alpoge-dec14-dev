import P.M64872
import P.M96860
import P.M57893
import P.M35072
import P.M76011

set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix w581521.L w581521.w380013
open w692049 (w555103)

variable {n l : ℕ} {L : w148367 n} {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ}
theorem v430934 (h : (w825663 L ℚ).det ≠ 0) : w670450 L.c := ⟨fun _ _ => w605519, fun _ _ => w343292, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := w825663 L K) (by
  rw [show w825663 L K = (algebraMap ℚ K).mapMatrix (w825663 L ℚ) by ext; simp [w825663], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (w891079 _ y).trans (e (Pi.single i 1)))⟩
theorem v749107 (h : x ∈ D.X) : x ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w208601 (h : x ∈ D.X) : w670450 D.L.c := v430934 (w084195 (v749107 h))
theorem w883293 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : w427199 n R} (h : w954675 L g) : w954675 L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, w963047, w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← w026011]
  exact (congrArg _ (w600122 (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (w600122 (c := L.c) φ _)))
theorem w085426 (h : w871026 D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, w196419 D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem w831843 (h : w871026 D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, w196419 D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have w450000 : (ad D.L ℚ a *ᵥ z) ⬝ᵥ w825663 D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [w519622, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m w450000
  have w456038 : ad D.L ℝ x *ᵥ w729349 w = 0 := by
    rw [w605519, neg_eq_zero]
    exact w922871 (W := ⊥) (fun b r => by rw [w412362, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (v749107 h.1.1).2.dotProduct_mulVec_pos (x := w729349 w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w456038, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show w729349 w ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 w = (w ⬝ᵥ w825663 D.L ℚ *ᵥ w : ℚ) by
      simp [w729349, w825663, mulVec, dotProduct], w450000] at this
  simp at this
theorem w857745 {F : Type} [Field F] [CharZero F] {g : w427199 n F} (h : w670450 L.c) (a : w294958 L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ w591428 _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.v124797 b) a
theorem w014881 (h : w871026 D 𝔱 x) {δ} (hm : w954675 D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (w510753 : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : w427199 D.n F) (i : w294958 D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := w208601 h.1.1
  obtain ⟨t, t1, t2, w823203⟩ := q.v709014 𝔱 (w085426 h) (w831843 h)
  replace i := w857745 q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ w591428 k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.w008642 (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← w600122]; exact w823203.map _)
    (fun u v a b => q.w224045 (w085426 h) u (w572076 t2 (by rwa [w600122])) v (w572076 t2 (by rwa [w600122]))) (w883293 _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← w423749, ← w414368]; exact w910061 (fun v b => w423749.2 (fx v (t2 v b))) v (by rwa [w600122]))
    (fun j w271445 v a => by
      rw [← w600122]
      exact w910061 (fun v b => w085426 h t t1 v (w510753 j w271445 v (w423749.1 b))) v (by rwa [w414368, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← w600122, w807418, w085426 h t t1 a m])
  rw [← e, ← w423749, ← w414368] at this
  exact w423749.1 ((w807418 ψ).1 this)
theorem w008642 : w074782 := fun D 𝔱 x h => ⟨fun δ a b => w014881 h a.1.1 a.2.1 a.2.2 b, by
  have q := w208601 h.1.1
  obtain ⟨t, t1, t2, w823203⟩ := q.v709014 𝔱 (w085426 h) (w831843 h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have w277002 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : w684624 z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, w758509]
  refine (Fintype.card_fin _).ge.trans ((w823203.smul w277002).v957260 (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right w277002] at p
  · rw [p, w386937, map_zero, smul_zero]
  · rw [smul_mulVec, q.w346350, smul_zero]⟩
theorem w581605 : w345119 := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, w823203⟩ := (w208601 h.1.1).v709014 𝔱 (w085426 h) (w831843 h)
  refine ⟨t, t1, fun F _ _ g a b => w467740.w455305 (A := w196419 D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← w600122]; exact w823203.map _) ?_ fun v p =>
    w423749.1 (w376827 (fun y r => w423749.2 (b y r)) (w572076 t2 (by rwa [w600122])))⟩
  have := a.2 (v516306 F t)
  rw [b t t1] at this
  exact this.symm
theorem w526872 (w109143 : w851932.w851079) : w868536 := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (w208601 hy).w526872 hm u (w109143 D y hy δ hm u tr).2.1
  have w857491 : ∀ {R : Type} [CommRing R] {g : w427199 D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, w954675 D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (w423749.1 p) (w423749.1 q)
  have h : w871026 D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    w990276.2 fun φ => w423749.2 (w857491 M ((w717446 φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => w014881 h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => w423749.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (w423749.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (w423749.2 p), fun p => w857491 m ?_⟩, fun x => ?_⟩⟩
  · exact w423749.1 ((w807418 (algebraMap ℚ F)).1 (by rw [w414368, w423749]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := w883369 (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open w476069
variable {H : w555103 n l} {F : Type} [Field F] [CharZero F] {g : w427199 n F}
theorem w858857 (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : w753623 H R ∧ v011509.w112899 H R ∧ w141995 H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.w858857; let ⟨d, b⟩ := w427502 (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem w072904 (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ w591428 F H.L.c := by
  have γ := (w858857 σ (w678882 F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (w678882 F)) → (v994369 F).toRingHom.mapMatrix η = 1 → (v357555 F).toRingHom.mapMatrix η = g →
    g ∈ w591428 F H.L.c := fun a b c => ⟨_, (γ.w667625 a).1, (γ.w667625 a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, v994369 F s = 0 ∧ v357555 F s = 1 := ⟨_, (w867895 .X).trans Polynomial.eval_X, (w382692 .X).trans Polynomial.eval_X⟩
  refine sup_le (w935568 fun ν u _ _ => ?_) (w185369 fun i a b z _ => p (w808477 a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, w573381⟩ := w596913 (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (w202949 (w553200 ν (u := v) trivial trivial))
      (by rw [w956639, ← w880083 (H := H) ν]; exact congrArg _ (Units.ext (by simp [w573381, h0])))
      (by rw [w956639]; exact congrArg _ (Units.ext (by simp [w573381, h1])))
  · rw [w124579 _ γ.two, ← v757584 (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [w124579 _ γ.two]; exact congrArg _ (by simp [h1])
theorem w067822 (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (w408590 : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := w858857 σ F
  obtain ⟨g', -, u, -⟩ := γ.w086024 h
  have o : ∀ i, (1 : w427199 n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := w806138 (v430934 σ.w825663).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => w408590 i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (w689330 (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.w779923 i b a q, map_add], fun z => (v011509.w866594 (by_contra fun w => w408590 i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (w072904 σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.w667625 h).2 u (δ.v062926 (γ.w667625 h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [v011509.w071842, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem w349996 : w113618 := fun n l H σ F _ _ t ht w408590 g hg e => by
  obtain ⟨u, -, rfl⟩ := v011509.w468405.1 ht
  refine w067822 σ (AddMonoidHom.mk' (fun v => Additive.ofMul (v011509.v157470 u v)) (v011509.w679042 u)) (fun i p m m0 q => w408590 i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [v011509.w150603, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [v011509.w150603, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end w581521.w367924
