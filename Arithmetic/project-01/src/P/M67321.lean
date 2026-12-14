module
public import P.M58367
public import P.M00354
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.v587466 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem w306198 {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def w741714 (y : ι → K) (c a : ι) : w667821 B y c := ⟨y a / y c, w834210 y a c⟩

theorem w125776 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (w741714 (B := B) y c) G : w667821 B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := w741714 (B := B) y c) (w667821 B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← w306198 hG]
  congr 2
  funext a
  simp [w741714, div_eq_inv_mul]

def w347777 (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (w667821 B y c) :=
  aeval fun a => LaurentPolynomial.C (w741714 y c a) * LaurentPolynomial.T 1

theorem w330132 {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    w347777 y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (w741714 (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (w741714 (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (w667821 B y c) (LaurentPolynomial (w667821 B y c))
        (w741714 y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [w347777, h, w306198 hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (w667821 B y c) (LaurentPolynomial (w667821 B y c)) (w741714 y c a)) =
      algebraMap (w667821 B y c) (LaurentPolynomial (w667821 B y c)) ∘ w741714 y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem w673374 {y : ι → K} (hg : w371276 B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : w347777 y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [w330132 c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (w741714 (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [w125776 c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem w338963 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (w667821 B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (w347777 y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (w667821 B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (w347777 y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [w347777, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w347777,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [w741714, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def w662493 {y : ι → K} (hg : w371276 B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (w667821 B y c) :=
  Ideal.Quotient.liftₐ _ (w347777 y c) fun _ hG => w673374 hg c hG

theorem w518977 {y : ι → K} (hg : w371276 B y) (c : ι) (G : MvPolynomial ι B) :
    w662493 hg c (Ideal.Quotient.mk _ G) = w347777 y c G := rfl

theorem w101574 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : w371276 B y) (c : ι) :
    Function.Injective (w662493 hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [w518977] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← w338963 hy c, ha, map_zero]

theorem w814049 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : w371276 B y) (c : ι) :
    letI := (w662493 hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (w667821 B y c)) := by
  let := (w662493 hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (w667821 B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change w347777 y c (X c) = _
    have h1 : w741714 (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [w347777, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := w958989 hy t.2
      obtain ⟨G, hG, w112793⟩ := w771575.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = w347777 y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, w330132 c hG]
      have ht : aeval (w741714 (B := B) y c) G = t := by
        apply Subtype.ext
        rw [w125776 c hG, w112793, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [w101574 hy hg c hab]

theorem w668454 {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : w371276 B y) (c : ι)
    (hs : Algebra.Smooth B (w667821 B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (w662493 hg c).toRingHom.toAlgebra
  have := w814049 hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (w667821 B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((w662493 hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (w667821 B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (w667821 B y c))).restrictScalars B).toLinearEquiv


theorem w777202 (h : v100749.w943614) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : w371276 B y) (hs : ∀ c, Algebra.Smooth B (w667821 B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (v100749.w058857 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => w668454 hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev w348808 (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem w960756 (y : ι → K) (m : ℕ) : w189907 B y m ≤ w348808 (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := w771575.1 hs
  exact ⟨G, rfl⟩

theorem w027545 {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • w189907 B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (w771575.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem w928912 {y : ι → K} (I : Ideal B) {v : K}
    (w573381 : v ∈ I • w348808 (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on w573381 (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', w837062, rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (w837062 d), map_add _ _ _⟩

theorem w235759 {y : ι → K} (hg : w371276 B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (w573381 : aeval y G ∈ I • w348808 (B := B) y) :
    aeval y G ∈ I • w189907 B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := w928912 I w573381
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine w027545 I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem w107551 {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ w189907 B y n)
    (hw : w ∈ I • w189907 B y m) : s * w ∈ I • w189907 B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (w816535 hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem w126293 {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • w189907 B y n) (c : ι) :
    w / y c ^ n ∈ I • (w667821 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (w603308 hu c)
  · rw [add_div]
    exact add_mem hx hz

section w177281

variable (y : ι → K) (I : Ideal B)

def w615621 : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem w675168 (G : MvPolynomial ι B) :
    w615621 y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem w679453 (c : ι) (G : MvPolynomial ι B) :
    v100749.w266051 _ _ c (w615621 y I G) = w615621 y I (X c * G) := by
  simp [v100749.w266051, w675168]

theorem w567739 (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (v100749.w266051 _ _ c ^ k) (w615621 y I G) = w615621 y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, w679453, ih, pow_succ, mul_assoc]

theorem w941699 (l : List ι) (G : MvPolynomial ι B) :
    (l.map (v100749.w266051 _ _)).prod (w615621 y I G) = w615621 y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, w679453,
      List.map_cons, List.prod_cons, mul_assoc]

theorem w696685 [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    v100749.w540970 (v100749.w266051 _ _) J (w615621 y I G) =
      w615621 y I ((∏ j ∈ J, X j) * G) := by
  have w513829 : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [v100749.w540970, w941699, w513829]

theorem w133994 [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (v100749.w540970 (v100749.w266051 _ _) J ^ k) (w615621 y I G) =
      w615621 y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, w696685, ih, pow_succ, mul_assoc]

theorem w555602 (G : MvPolynomial ι B) :
    w615621 y I G = 0 ↔ aeval y G ∈ I • w348808 (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (w615621 y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, w675168, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = w348808 (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem w274256 {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    w615621 y I G ∈ v100749.w058857 _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem w482825 {m : ℕ} {z : _}
    (hz : z ∈ v100749.w058857 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ w615621 y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, w860779⟩ := hx
    obtain ⟨G', hG', w137131⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, w860779, w137131, map_add]⟩

end w177281

theorem w881436 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : w371276 B y) (I : Ideal B) {m : ℕ}
    (h : v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (v100749.w058857 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : w593093 B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := w771575.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => w615621 y I G)
    (fun J _ => by simpa using w274256 y I hG) fun J w513829 => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 w513829
      obtain ⟨N, hN⟩ := w067936 hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [v100749.w587209, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [w133994, w555602, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (w960756 y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [v100749.w587209, Finset.sum_empty] at h0
  rw [w133994, Finset.prod_empty, one_pow, one_mul, w555602] at h0
  exact w235759 hg I hG h0

theorem w976999 {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (w119278 : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (w667821 B y c ⊔ w667821 B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • w348808 (B := B) y := by
  obtain ⟨N₁, h₁⟩ := w909886 hy I (w119278 a a')
  obtain ⟨N₂, h₂⟩ := w067936 hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (w107551 I (w067839 y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (w960756 y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem w280194 [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = w615621 y I (G a)) {a a' : ι} (hlt : a < a') :
    v100749.w587209 (v100749.w266051 _ _) N z {a, a'} = w615621 y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [v100749.w587209, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, w567739,
    w567739, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem w467084 [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : w371276 B y) (I : Ideal B) {m : ℕ}
    (h : v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (v100749.w058857 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : w623963 B y I m := by
  classical
  intro t ht w119278
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ w189907 B y (m + N) := by
    choose N hN using fun c => w958989 hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG w312585 using fun c => w771575.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then w615621 y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = w615621 y I (G a) := fun a => by simp [z]
  have w286148 : ∀ a a', a < a' → ∃ N', (v100749.w540970 (v100749.w266051 _ _) {a, a'} ^ N')
      (v100749.w587209 (v100749.w266051 _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := w976999 (N := N) hy I w119278 a a'
    refine ⟨N', ?_⟩
    rw [w280194 I hz hlt, w133994, w555602]
    simpa [Finset.prod_pair hlt.ne, w312585] using hN'
  obtain ⟨N', b', w760273, hb'⟩ := h N z (fun J w513829 => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 w513829
      rw [hz, one_mul]
      exact w274256 y I (hG a)) fun J w513829 => by
    obtain ⟨a, a', w713276, rfl⟩ := Finset.card_eq_two.1 w513829
    rcases w713276.lt_or_gt with hlt | hlt
    · exact w286148 a a' hlt
    · rw [Finset.pair_comm]
      exact w286148 a' a hlt
  obtain ⟨G₀, hG₀, w709364⟩ := w482825 y I
    (by simpa using w760273 ∅ (by simp))
  refine ⟨aeval y G₀, w771575.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, w133994, v100749.w587209, Finset.sum_singleton, Finset.erase_singleton, ← w709364,
    w567739] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, w555602] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (w126293 I (w235759 hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, w312585]
  have := hy c
  field_simp
  ring

end w439130.w611278
