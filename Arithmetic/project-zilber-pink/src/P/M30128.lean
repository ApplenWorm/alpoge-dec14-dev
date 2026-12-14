import P.M96737
import P.M60058
import P.M60748

set_option autoImplicit false
noncomputable section
namespace w837530.T
open MvPolynomial Filter Topology Set w810138.F
open w810138 (w478944)
open w175273.T (w844588 w576349)
open w175273.M (w248185)
open w175273.w323815 (w203803 w854379 w864450 w849590 w822678)
variable {A A' κ κ' : Type}

def v699124 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
  zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}
theorem den (sp : w701412) (w807418 : v699124) [Fintype κ] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (φ : MvPolynomial κ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure {y | ∃ ψ : R →+* ℂ, ψ h ≠ 0 ∧ ∀ f, ψ (φ f) = eval y f} := by
  have : Algebra.FiniteType φ.range R := .of_restrictScalars_finiteType ℂ _ _
  obtain ⟨⟨_, d, rfl⟩, d0, hd⟩ := sp φ.range R Subtype.val_injective h h0
  refine (w807418 κ _ d (RingHom.ker_isPrime φ) fun z => d0 (Subtype.ext z)).trans (closure_mono fun y ⟨u, v⟩ => ?_)
  obtain ⟨χ, e⟩ : ∃ χ : φ.range →+* ℂ, ∀ f, χ (φ.rangeRestrict f) = eval y f :=
    ⟨φ.rangeRestrict.toRingHom.liftOfSurjective φ.rangeRestrict_surjective ⟨eval y, fun f z => u f (congrArg Subtype.val z)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  obtain ⟨ψ, a, b⟩ := hd ℂ χ ((e d).trans_ne v)
  exact ⟨ψ, a, fun f => (b (φ.rangeRestrict f)).trans (e f)⟩
theorem w667821 (sp : w701412) (w807418 : v699124) [Fintype κ] [Fintype κ'] {P : Ideal (MvPolynomial κ' ℂ)} (pr : P.IsPrime) (Q : κ → MvPolynomial κ' ℂ) {g h}
    (w586492 : g ∉ P) (h0 : h ∉ P) {y : κ → ℂ}
    (hy : ∀ f, (∀ x ∈ zeroLocus ℂ P, eval x g ≠ 0 → eval (fun i => eval x (Q i) / eval x g) f = 0) → eval y f = 0) :
    y ∈ closure {y | ∃ x ∈ zeroLocus ℂ P, eval x g ≠ 0 ∧ eval x h ≠ 0 ∧ y = fun i => eval x (Q i) / eval x g} := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors (x := Ideal.Quotient.mk P g) (mt Ideal.Quotient.eq_zero_iff_mem.1 w586492)
  let R := Localization.Away (Ideal.Quotient.mk P g)
  have : IsDomain R := IsLocalization.isDomain_localization le
  have : Algebra.FiniteType ℂ R := .trans (S := MvPolynomial κ' ℂ ⧸ P) inferInstance inferInstance
  let ι : MvPolynomial κ' ℂ →+* R := (algebraMap _ R).comp (Ideal.Quotient.mk P)
  obtain ⟨v, w136914⟩ : ∃ v, ι g * v = 1 := ⟨_, IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P g)⟩
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval fun i => ι (Q i) * v
  have cc : ∀ z, φ (C z) = ι (C z) := fun z => (algHom_C φ z).trans (IsScalarTower.algebraMap_apply ℂ (MvPolynomial κ' ℂ ⧸ P) R z)
  have key : ∀ (ψ : R →+* ℂ) x, (∀ G, ψ (ι G) = eval x G) → eval x g ≠ 0 ∧ ∀ i, ψ (φ (X i)) = eval x (Q i) / eval x g := fun ψ x e => by
    have := congrArg ψ w136914
    rw [map_mul, map_one, e] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, fun i => by rw [aeval_X, map_mul, e, eq_inv_of_mul_eq_one_right this, div_eq_mul_inv]⟩
  refine closure_mono ?_ (den sp w807418 φ (h := ι h) (fun z => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (IsLocalization.injective R le
    (z.trans (map_zero _).symm)))) fun f z => hy f fun x u w => ?_)
  · rintro y ⟨ψ, a, b⟩
    have e : ∀ G, ψ (ι G) = eval (fun i => ψ (ι (X i))) G := RingHom.congr_fun (f := ψ.comp ι)
      (ringHom_ext (fun z => ((congrArg ψ (cc z)).symm.trans (b _)).trans ((eval_C z).trans (eval_C z).symm)) fun i => by rw [eval_X]; rfl)
    refine ⟨_, fun G m => (e G).symm.trans ?_, (key ψ _ e).1, e h ▸ a, funext fun i => ((b _).trans (eval_X i)).symm.trans ((key ψ _ e).2 i)⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero]
  · obtain ⟨ψ, e⟩ : ∃ ψ : R →+* ℂ, ∀ G, ψ (ι G) = eval x G :=
      ⟨IsLocalization.Away.lift (Ideal.Quotient.mk P g) (g := Ideal.Quotient.lift P (eval x) u) (Ne.isUnit w),
        fun G => IsLocalization.Away.lift_eq _ _ _⟩
    refine (RingHom.congr_fun (f := ψ.comp φ) (ringHom_ext (fun z => ((congrArg ψ (cc z)).trans (e _)).trans
      ((eval_C z).trans (eval_C z).symm)) fun i => ((key ψ x e).2 i).trans (by rw [eval_X])) f).symm.trans ?_
    exact (congrArg ψ z).trans (map_zero _)
theorem w929155 (v : κ → ℂ) : w478944 v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem hyp (X : Set A) (Θ : A → κ → ℂ) {n : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous n) :
    v556251 X (w357546 Θ) {p ∈ X | eval (Θ p) P = 0} :=
  w844588.2 ⟨fun _ u => u.1, fun _ a b => ⟨n, P, h, fun _ u => u.2, fun z => b ⟨a, z⟩⟩⟩

variable (X : Set A) (X' : Set A') (Θ : A → κ → ℂ) (w223361 : A' → κ' → ℂ) (J : A → A')
def up (Z : Set A) : Set A' := {w ∈ X' | ∃ p ∈ Z, w478944 (w223361 (J p)) (w223361 w)}
def w080424 (W : Set A') : Set A := {q ∈ X | ∃ p ∈ X, w478944 (Θ p) (Θ q) ∧ J p ∈ W}
variable [TopologicalSpace A]
structure w775528 : Prop where
  w097175 : ∃ 𝒯, v827334 X Θ 𝒯
  w524794 : ∃ 𝒯, v827334 X' w223361 𝒯
  mem : MapsTo J X X'
  cl : v556251 X' (w357546 w223361) (up X' w223361 J X)
  reg : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (w223361 (J q)) Q = μ q * Θ q i
  fin : ∀ W, v556251 X' (w357546 w223361) W → ∃ 𝒞 : Set (Set A'), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, v556251 X' (w357546 w223361) Y ∧ dim X' (w357546 w223361) Y = dim X' (w357546 w223361) W) ∧ ∀ q ∈ X, q ∈ w080424 X Θ J W ↔ J q ∈ ⋃₀ 𝒞
  w130284 : (∀ c, ContinuousOn (Θ · c) X) ∧ ∀ c, ContinuousOn (fun p => w223361 (J p) c) X
  w749805 : ∀ p ∈ X, ∀ c, Θ p c ≠ 0 → ∃ K ⊆ X, IsCompact K ∧
    ∀ᶠ u in 𝓝 (v343061 Θ c p), ∀ z ∈ X, Θ z c ≠ 0 → v343061 Θ c z = u → ∃ q ∈ K, w478944 (Θ q) (Θ z)
variable {X X' Θ w223361 J} (h : w775528 X X' Θ w223361 J) {V Z : Set A} {W W' : Set A'}
include h
theorem w775528.v477196 {p q : A} (a : p ∈ X) (b : q ∈ X) : w478944 (w223361 (J p)) (w223361 (J q)) → w478944 (Θ p) (Θ q) := by
  rintro ⟨s, s0, e⟩
  obtain ⟨m, μ, m0, k⟩ := h.reg p a
  have w : ∀ i, μ q * Θ q i = s ^ m * μ p * Θ p i := fun i => by
    obtain ⟨Q, u, v⟩ := k i
    rw [← v q b, e, w581521.w406886.w145791 u, v p a, mul_assoc]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (h.w097175.choose_spec.ne p a)
  have z := mul_ne_zero (pow_ne_zero m s0) m0
  have q0 : μ q ≠ 0 := left_ne_zero_of_mul ((w i).trans_ne (mul_ne_zero z n))
  exact ⟨s ^ m * μ p / μ q, div_ne_zero z q0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w, mul_div_cancel_left₀ _ q0]⟩
theorem w775528.w190987 (c : v556251 X (w357546 Θ) Z) : v556251 X' (w357546 w223361) (up X' w223361 J Z) := w844588.2 ⟨fun _ u => u.1, fun w a n => by
  by_cases y : w ∈ up X' w223361 J X
  · obtain ⟨-, p, u, v⟩ := y
    obtain ⟨k, P, hP, z, z0⟩ := (w844588.1 (w175273.T.lift (φ' := fun q => w223361 (J q)) c h.reg)).2 p u fun m => n ⟨a, p, m, v⟩
    exact ⟨k, P, hP, fun q ⟨_, t, m, e⟩ => (w248185 hP e).2 (z t m), mt (w248185 hP v).1 z0⟩
  · obtain ⟨k, P, hP, z, z0⟩ := (w844588.1 h.cl).2 w a y
    exact ⟨k, P, hP, fun q ⟨o, t, m, e⟩ => z q ⟨o, t, (w844588.1 c).1 m, e⟩, z0⟩⟩
theorem w775528.ex (c : v556251 X' (w357546 w223361) W) (s : W ⊆ up X' w223361 J X) {w} (m : w ∈ W) :
    ∃ p ∈ w080424 X Θ J W, J p ∈ W ∧ w478944 (w223361 (J p)) (w223361 w) :=
  let ⟨_, p, u, v⟩ := s m
  have t := w576349 c m (h.mem u) (w203803 v)
  ⟨p, ⟨u, p, u, w929155 _, t⟩, t, v⟩
theorem w775528.w349050 (c : v556251 X (w357546 Θ) Z) (s : W ⊆ up X' w223361 J Z) : w080424 X Θ J W ⊆ Z := fun _ ⟨a, _, b, e, m⟩ =>
  let ⟨_, _, u, v⟩ := s m
  w576349 c (w576349 c u b (h.v477196 ((w844588.1 c).1 u) b v)) a e
variable [Fintype κ] [Fintype κ'] [T2Space A] (G : w228282.w486896)
include G
omit [Fintype κ] in
theorem w775528.w115587 (c : v556251 X' (w357546 w223361) W) {K : Set A} (s : K ⊆ X) (k : IsCompact K) : IsCompact (K ∩ w080424 X Θ J W) := by
  obtain ⟨𝒞, f, a, b⟩ := h.fin W c
  obtain ⟨T, t, e⟩ := ((G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ h.w524794.choose_spec).1).2.2.1 𝒞 f fun Y u => (a Y u).1).1
  convert k.inter_right (isClosed_biInter (s := T) (f := fun F => K ∩ (fun p => F (J p)) ⁻¹' {0}) fun F u => ?_) using 1
  · exact Set.ext fun q => and_congr_right fun m => (b q (s m)).trans (by
      rw [e]; exact ⟨fun u => mem_biInter fun F v => ⟨m, u.2 F v⟩, fun u => ⟨h.mem (s m), fun F v => (mem_iInter₂.1 u F v).2⟩⟩)
  · obtain ⟨_, P, -, -, rfl⟩ := t u
    exact ((P.continuous_eval.comp_continuousOn (continuousOn_pi.2 h.w130284.2)).mono s).preimage_isClosed_of_isClosed k.isClosed
      isClosed_singleton
variable (w807418 : v699124)
include w807418
theorem w775528.w026921 (o : w989219 X' (w357546 w223361) W) (s : W ⊆ up X' w223361 J X) : v556251 X (w357546 Θ) (w080424 X Θ J W) :=
    w844588.2 ⟨fun _ u => u.1, fun p a n => by_contra fun z => n (by
  have z : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ q ∈ w080424 X Θ J W, eval (Θ q) P = 0) → eval (Θ p) P = 0 :=
    fun k P u v => by_contra fun w => z ⟨k, P, u, v, w⟩
  obtain ⟨𝒯, w097175⟩ := h.w097175
  obtain ⟨w942810, w524794⟩ := h.w524794
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (w097175.ne p a)
  obtain ⟨q₀, b, q0, w579066⟩ : ∃ q ∈ X, Θ q c ≠ 0 ∧ J q ∈ W := by_contra fun y => c0 ((eval_X c).symm.trans (z 1 _ (isHomogeneous_X ℂ c)
    fun q ⟨_, t, u, e, m⟩ => (eval_X c).trans (by_contra fun x => y ⟨t, u, w854379 e x, m⟩)))
  obtain ⟨m, μ, m0, k⟩ := h.reg q₀ b
  choose Q hQ w137746 using k
  obtain ⟨c', c1⟩ := Function.ne_iff.1 (w524794.ne _ (h.mem b))
  obtain ⟨w456038, w475049⟩ := (G.f.w227671 _ _ X' w223361 w942810 w524794).2 c'
  obtain ⟨pr, hW, T, t, χ⟩ := w456038 W o ⟨_, w579066, c1⟩
  have ev : ∀ q ∈ X, ∀ i, eval (v343061 w223361 c' (J q)) (Q i) = (w223361 (J q) c')⁻¹ ^ m * μ q * Θ q i := fun q u i => by
    rw [mul_assoc, ← w137746 i q u, ← w581521.w406886.w145791 (hQ i)]
    exact congrArg (eval · _) (funext fun _ => div_eq_inv_mul _ _)
  have w022064 : ∀ q ∈ X, eval (v343061 w223361 c' (J q)) (Q c) ≠ 0 → Θ q c ≠ 0 ∧
      (fun i => eval (v343061 w223361 c' (J q)) (Q i) / eval (v343061 w223361 c' (J q)) (Q c)) = v343061 Θ c q := fun q u v => by
    simp only [ev q u] at v ⊢
    exact ⟨right_ne_zero_of_mul v, funext fun i => mul_div_mul_left _ _ (left_ne_zero_of_mul v)⟩
  have nz : ∀ q ∈ X, eval (w223361 (J q)) (.X c' * Q c) ≠ 0 → w223361 (J q) c' ≠ 0 ∧ eval (v343061 w223361 c' (J q)) (Q c) ≠ 0 := fun q u v => by
    rw [map_mul, eval_X, w137746 c q u, mul_ne_zero_iff] at v
    exact ⟨v.1, by rw [ev q u, mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero v.1)) v.2⟩
  have n0 : eval (w223361 (J q₀)) (.X c' * Q c) ≠ 0 := by rw [map_mul, eval_X, w137746 c _ b]; exact mul_ne_zero c1 (mul_ne_zero m0 q0)
  have hc := (isHomogeneous_X ℂ c').mul (hQ c)
  suffices cl : v343061 Θ c p ∈ closure (v343061 Θ c '' {z ∈ w080424 X Θ J W | Θ z c ≠ 0}) by
    obtain ⟨K, s1, s2, w624511⟩ := h.w749805 p a c c0
    obtain ⟨q, ⟨u, -, q', u', e', v⟩, w, e⟩ := w175273.w323815.v500975 (W := w080424 X Θ J W) (h.w115587 G o.1 s1 s2) (fun x u => w097175.ne x (s1 u.1))
      (fun c => (h.w130284.1 c).mono fun x u => s1 u.1) (w624511.mono fun y u x ⟨v, t, t1, t2, w823203⟩ w e => let ⟨q, k, l⟩ := u x v w e
        ⟨q, ⟨k, s1 k, t, t1, w864450 t2 (w203803 l), w823203⟩, l⟩) cl
    exact ⟨a, q', u', w864450 e' (w849590 w c0 e), v⟩
  refine closure_mono ?_ (w667821 G.f.w067705 w807418 pr Q (fun x => (nz _ b n0).2 (w822678.1 x _ w579066 c1)) χ fun f y => ?_)
  · rintro _ ⟨x, u, v, w, rfl⟩
    obtain ⟨y, w223984, -, rfl⟩ := (w475049 _ fun f u => w822678.2 fun y v => w822678.1 u y ((w844588.1 o.1).1 v)).1 x u ⟨T, t, by
      simpa only [map_prod, eval_X] using w⟩
    obtain ⟨q, w087246, -, w358612⟩ := h.ex o.1 s (hW.le w223984)
    rw [show v343061 w223361 c' y = v343061 w223361 c' (J q) from funext (w228282.C.w909157 w358612 c')] at v ⊢
    exact ⟨q, ⟨w087246, (w022064 q w087246.1 v).1⟩, (w022064 q w087246.1 v).2.symm⟩
  · obtain ⟨n, F, f1, f2⟩ := w228282.C.w447211 f c
    refine (f2 _).1 (z n F f1 fun q u => (h.w349050 (hyp X Θ f1) ((o.2.2 _ _ (h.w190987 (hyp X Θ f1)) (hyp X' w223361 hc) fun w v =>
      or_iff_not_imp_right.2 fun x => ?_).resolve_right fun x => n0 (x w579066).2) u).2) c0
    obtain ⟨t, ⟨t1, -⟩, t2, w823203⟩ := h.ex o.1 s v
    obtain ⟨r1, r2⟩ := nz t t1 fun e => x ⟨(s v).1, (w248185 hc w823203).2 e⟩
    exact ⟨(s v).1, t, ⟨t1, (f2 _).2 fun _ => (congrArg (eval · f) (w022064 t t1 r2).2).symm.trans
      (y _ (fun P u => w822678.1 u _ t2 r1) r2)⟩, w823203⟩)⟩
theorem w775528.w300553 (o : w989219 X' (w357546 w223361) W) (s : W ⊆ up X' w223361 J X) : w989219 X (w357546 Θ) (w080424 X Θ J W) :=
  ⟨h.w026921 G w807418 o s, let ⟨_, m⟩ := o.2.1; (h.ex o.1 s m).imp fun _ u => u.1, fun _ _ y z t =>
    (o.2.2 _ _ (h.w190987 y) (h.w190987 z) fun _ m => let ⟨p, u, _, v⟩ := h.ex o.1 s m
      (t u).imp (fun k => ⟨(s m).1, p, k, v⟩) fun k => ⟨(s m).1, p, k, v⟩).imp (h.w349050 y) (h.w349050 z)⟩
theorem w775528.w104384 (o : w989219 X' (w357546 w223361) W) (s : W ⊆ up X' w223361 J X) : dim X (w357546 Θ) (w080424 X Θ J W) = dim X' (w357546 w223361) W := by
  obtain ⟨-, -, w074350, -, w888237⟩ := G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ h.w097175.choose_spec).1
  obtain ⟨m1, w066881, w894543, w258653, w743280⟩ := G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ h.w524794.choose_spec).1
  have mono : ∀ {Y Y' : Set A'}, Y ⊆ Y' → w080424 X Θ J Y ⊆ w080424 X Θ J Y' := fun t _ ⟨a, p, b, e, m⟩ => ⟨a, p, b, e, t m⟩
  have le : ∀ n W, w989219 X' (w357546 w223361) W → W ⊆ up X' w223361 J X → n ∈ v043199 X (w357546 Θ) (w080424 X Θ J W) → n ≤ dim X' (w357546 w223361) W := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rintro W o s ⟨c, c1, c2⟩
      obtain ⟨v, t⟩ := c2 (Fin.last n).castSucc
      obtain ⟨f, e⟩ := w066881 _ (m1 _ _ o.1 (h.w190987 v.1))
      obtain ⟨_, ⟨Y, ⟨⟨w223984, y2⟩, -⟩, rfl⟩, y⟩ := (w074350 _ (f.image (w080424 X Θ J)) (forall_mem_image.2 fun Y y =>
        h.w026921 G w807418 y.1.1 fun w m => s (y.1.2 m).1)).2 _ v fun q m => by
          obtain ⟨a, p, b, k, l⟩ := t m
          obtain ⟨Y, y, u⟩ := e.le ⟨l, h.mem b, p, w576349 v.1 m b (w203803 k), w929155 _⟩
          exact ⟨_, ⟨Y, y, rfl⟩, a, p, b, k, u⟩
      refine (ih Y w223984 (fun w m => s (y2 m).1) ⟨fun i => c i.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
        ⟨(c2 _).1, Subset.trans (c1.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last)) y⟩⟩).trans_lt ((w743280 Y w223984).2 W o
        ⟨fun w m => (y2 m).1, fun k => (c1 (Fin.castSucc_lt_last _)).2 ((c2 _).2.trans (h.w349050 v.1 fun w m => (y2 (k m)).2))⟩)
  refine le_antisymm (le _ W o s (w888237 _ (h.w300553 G w807418 o s)).1.1) ((w888237 _ (h.w300553 G w807418 o s)).1.2 ?_)
  obtain ⟨c, c1, c2⟩ := (w743280 W o).1.1
  refine ⟨fun i => w080424 X Θ J (c i), fun i k l => ⟨mono (c1 l).1, fun t => ?_⟩, fun i =>
    ⟨h.w300553 G w807418 (c2 i).1 ((c2 i).2.trans s), mono (c2 i).2⟩⟩
  obtain ⟨𝒞, f, a, b⟩ := h.fin _ (c2 i).1.1
  obtain ⟨Y, y, u⟩ := (w894543 𝒞 f fun Y u => (a Y u).1).2 _ (c2 k).1 fun w m => by
    obtain ⟨p, u, -, v⟩ := h.ex (c2 k).1.1 ((c2 k).2.trans s) m
    obtain ⟨Y, y, z⟩ := (b p u.1).1 (t u)
    exact ⟨Y, y, w576349 (a Y y).1 z (s ((c2 k).2 m)).1 v⟩
  exact ((w743280 _ (c2 i).1).2 _ (c2 k).1 (c1 l)).not_ge ((w258653 _ _ u).trans_eq (a Y y).2)
end w837530.T
