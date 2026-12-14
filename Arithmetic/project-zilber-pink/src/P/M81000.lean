import P.M11612
import P.M00576
import P.M26734
import P.M54552
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w579530
open Matrix w380013 w380013.w559729 TensorProduct
open Lie (v298013)
open w692049 (w555103)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' : w798693 p W m}

theorem w875217 {a b : A} : mk (w584435 p A) a = mk (w584435 p A) b ↔ (p : A) ∣ a - b := Ideal.Quotient.eq.trans mem_span_singleton
abbrev w693447 (f : A →+* B) : A ⧸ w584435 p A →+* B ⧸ w584435 p B := Ideal.quotientMap _ f (w581521.w568236.v011502 f)
theorem w055653 (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, i.comp g = F :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), RingHom.ext fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem v236714 {β : A →+* B} (s : v795985 p β) (F : S →+* B ⧸ w584435 p B) (k : ∀ v, ∃ a, F v = mk _ (β a)) :
    ∃ g : S →+* A ⧸ w584435 p A, (w693447 β).comp g = F :=
  w055653 _ (Ideal.quotientMap_injective' (f := β) (I := w584435 p B) (J := w584435 p A) fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) F fun v =>
    (k v).elim fun a e => ⟨mk _ a, e.symm⟩
theorem w345127 {i : A →+* B} {f : A ⧸ w584435 p A →+* S} {q : B →+* S} (h : f.Etale) (s : Function.Surjective q)
    (k : RingHom.ker q = w584435 p B) (e : q.comp i = f.comp (mk _)) : w377851 p i := by
  let ε := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  exact ⟨ε.symm.toRingHom.comp f, RingHom.Etale.respectsIso.1 f ε.symm h, RingHom.ext fun a =>
    ε.symm_apply_eq.2 (DFunLike.congr_fun e a).symm⟩
theorem w805016 [IsDomain A] [Nontrivial B] {f : A →+* B} (h : f.Etale) : Function.Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective A B
theorem w519701 [IsDomain B] {f : A →+* B} (h : f.Etale) {Q : Ideal B} [Q.IsPrime] (e : Q.comap f ≤ RingHom.ker f) : Q = ⊥ := by
  algebraize [f]
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) e)).symm
theorem w546767 {ι : Type*} [Finite ι] (d : U.w806956) {𝒪} (h : U.w962158 𝒪) (T : ι → Set (U.S →+* W)) (k : ∀ z ∈ U.w380327, z ∈ 𝒪 → ∃ i, z ∈ T i) :
    ∃ i, U.w962158 (T i) := by
  cases nonempty_fintype ι
  by_contra n
  simp only [not_exists, w798693.w962158, not_forall] at n
  choose f a b using n
  obtain ⟨i, -, c⟩ := (Ideal.IsPrime.prod_mem_iff (hp := d)).1 (mem_span_singleton.2 (h (∏ i, f i) fun z s o => by
    obtain ⟨i, t⟩ := k z s o
    exact (a i z s t).trans (map_dvd z (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))))
  exact b i (mem_span_singleton.1 c)
theorem w952436 (d : U.w806956) {𝒪} (h : U.w962158 𝒪) : ∃ z ∈ U.w380327, z ∈ 𝒪 := by
  by_contra n
  exact d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 (h 1 fun z a b => absurd ⟨z, a, b⟩ n)))
theorem w232352 {π 𝒪} (a : w954675 U V π) (s : v795985 p π) (h : V.w962158 {z | z.comp π ∈ 𝒪}) : U.w962158 𝒪 :=
  fun f u => s f (h _ fun z b c => u (z.comp π) ((a.w403562 z).trans b) c)
variable (w : w371044 p W)
include w
theorem w027390 (d : U.w806956) {𝒪} (h : U.w962158 𝒪) {f} (n : ¬ (p : U.S) ∣ f) : U.w962158 {z | z ∈ 𝒪 ∧ IsUnit (z f)} := fun g u =>
  mem_span_singleton.1 ((d.mem_or_mem (mem_span_singleton.2 (h (f * g) fun z s o => by
    rw [map_mul]
    by_cases c : (p : W) ∣ z f
    exacts [c.mul_right _, (u z s ⟨o, w113031 w.2.1 w.2.2.1 c⟩).mul_left _]))).resolve_left fun c => n (mem_span_singleton.1 c))
theorem v807956 (w410163 : w842124) (h : U.S) {P : Ideal U.S} (q : P.IsPrime) (n : h ∉ P) (w462872 : (p : U.S) ∈ P) (k : ∀ a ∈ P, (p : U.S) ∣ h * a) :
    ∃ (V : w798693 p W m) (π : _), w954675 U V π ∧ V.w806956 ∧ IsUnit (π h) ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (w584435 p T) T →
      IsUnit (u h) → ∃ z : V.S →+* T, z.comp π = u := by
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := (w410163 p W m U w).2.2.2.2.1 h
  have i : ∀ a, (p : V.S) ∣ π a → a ∈ P := fun a c => (h4 a c).elim fun k c =>
    (q.mem_or_mem (P.mem_of_dvd c w462872)).resolve_left fun u => n (q.mem_of_pow_mem _ u)
  have j : ∀ a b k, (p : V.S) ∣ π h ^ k * b - π a → a ∈ P → b ∈ w584435 p V.S := fun a b l c u => mem_span_singleton.2
    ((h2.pow l).dvd_mul_left.1 ((dvd_sub_left (h2.dvd_mul_left.1 (map_mul π h a ▸ w669836 π (k a u)))).1 c))
  refine ⟨V, π, h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (i 1 (mem_span_singleton.1 (t.ge trivial)))), fun {a b} c => ?_⟩, h2,
    fun T _ u c t => (h5 T u c t).exists⟩
  obtain ⟨a', k, ha⟩ := h3 a
  obtain ⟨b', l, hb⟩ := h3 b
  refine (q.mem_or_mem (i (a' * b') ?_)).imp (j _ _ _ ha) (j _ _ _ hb)
  convert dvd_sub (dvd_sub ((mem_span_singleton.1 c).mul_left (π h ^ k * π h ^ l)) (ha.mul_right (π h ^ l * b))) (hb.mul_left (π a')) using 1
  rw [map_mul]; ring
theorem w378500 (w410163 : w842124) (U : w798693 p W m) : ∃ (n : ℕ) (ε : Fin n → U.S) (V : Fin n → w798693 p W m) (π : ∀ i, U.S →+* (V i).S),
    (∀ (A : Type) [CommRing A] (z : U.S →+* A), w590302 p A → (w584435 p A).IsMaximal → ∃ i, IsUnit (z (ε i))) ∧ ∀ i, w954675 U (V i) (π i) ∧ (V i).w806956 ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T),
      IsAdicComplete (w584435 p T) T → IsUnit (u (ε i)) → ∃ z : (V i).S →+* T, z.comp (π i) = u := by
  obtain ⟨n, ε, o, pr⟩ := (w410163 p W m U w).2.2.2.2.2
  choose V π a b _ c using fun i => v807956 w w410163 (ε i) (pr i) (fun u => (pr i).ne_top (Ideal.eq_top_of_isUnit_mem _
    (add_mem (Ideal.subset_span (.inr rfl)) u) (by rw [sub_add_cancel]; exact isUnit_one))) (Ideal.subset_span (by simp)) fun a u => by
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 u
      exact ⟨ε i * x, by linear_combination (-y) * (o.idem i).eq⟩
  refine ⟨n, ε, V, π, fun A _ z q r => ?_, fun i => ⟨a i, b i, c i⟩⟩
  by_contra k
  refine r.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  rw [← map_one z, ← o.complete, map_sum]
  exact Finset.dvd_sum fun i _ => by_contra fun t => k ⟨i, w113031 q r t⟩
theorem w191749 (w410163 : w914625) (d : U.w806956) {z θ} (s : z ∈ U.w380327) (h : U.w213904 z θ) : v795985 p θ := fun r c => by
  obtain ⟨t, a, b⟩ := (w410163 p W m U w z s).2 θ h r 0 (Ideal.span_mono (by simp) (mem_span_singleton.2 c))
  rw [Ideal.span_pair_comm, Ideal.span_insert_zero] at b
  exact mem_span_singleton.1 ((d.mem_or_mem b).resolve_left fun u =>
    w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (w581521.w568236.v011502 z u) a))
theorem w514506 (w910061 : w748115) (w410163 : w258687) {ι : Type} (V : ι → w798693 p W m) (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, w954675 U (V i) (π i)) (s : Finset ι) :
    ∃ (T : w798693 p W m) (τ : U.S →+* T.S) (ρ : ∀ i ∈ s, (V i).S →+* T.S), w954675 U T τ ∧ (∀ i a, (ρ i a).comp (π i) = τ) ∧
      ∀ (A : Type) [CommRing A] (u : U.S →+* A) (v : ∀ i, (V i).S →+* A), IsAdicComplete (w584435 p A) A → (∀ i, (v i).comp (π i) = u) →
        ∃ z : T.S →+* A, z.comp τ = u ∧ ∀ i a, z.comp (ρ i a) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, .id _, fun _ a => absurd a (by simp), w954675.v011996, by simp, fun A _ u _ _ _ => ⟨u, rfl, by simp⟩⟩
  | insert j s n ih =>
    obtain ⟨T, τ, ρ, a, b, c⟩ := ih
    obtain ⟨T', α, β, d, -, e, f⟩ := w938532 w w910061 w410163 a (h j)
    have : ∀ i ∈ insert j s, ∃ r : (V i).S →+* T'.S, r.comp (π i) = α.comp τ ∧ ∀ (A : Type) [CommRing A] (v : ∀ i, (V i).S →+* A)
        (z : T'.S →+* A), (∀ i a, (z.comp α).comp (ρ i a) = v i) → z.comp β = v j → z.comp r = v i := fun i k => by
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [⟨β, e, fun _ _ _ _ _ t => t⟩, ⟨α.comp (ρ i k), by rw [RingHom.comp_assoc, b], fun _ _ _ _ t _ => t i k⟩]
    choose r r1 r2 using this
    refine ⟨T', α.comp τ, r, a.comp d, r1, fun A _ u v k l => ?_⟩
    obtain ⟨z, w617143, w020316⟩ := c A u v k l
    obtain ⟨y, rfl, y2⟩ := f A z (v j) k ((l j).trans w617143.symm)
    exact ⟨y, w617143, fun i a => r2 i a A v y w020316 y2⟩
theorem w689368 (w410163 : w258687) (θ : U.S →+* A) (h : IsHausdorff (w584435 p A) A) (δ : Fin m → w927134 A)
    (k : ∀ i l, δ i (θ (U.t l)) = if i = l then 1 else 0) (d : w927134 U.S) : ∃ d' : w927134 A, ∀ f, d' (θ f) = θ (d f) := by
  obtain ⟨-, c, -, b, -⟩ := w410163 p W m U w
  refine ⟨∑ i, θ (d (U.t i)) • δ i, fun f => ?_⟩
  rw [b A θ _ h, show d f = _ from b U.S (.id _) d U.pad.2.toIsHausdorff f, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact congrArg _ ((congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => θ (d (U.t i)) • δ i) Finset.univ) _).trans (by simp [k]))
theorem w614456 (w410163 : w258687) (θ : U.S →+* A) (h : IsHausdorff (w584435 p A) A) (d : w927134 A) (c : W) : d (θ (U.j c)) = 0 := by
  obtain ⟨-, δ, a, b, -⟩ := w410163 p W m U w
  rw [b A θ d h]; simp [(a _).1]
theorem w199640 (d : U.w806956) [IsDomain (R ⧸ w584435 p R)] {t : Fin m → R} {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i)
    (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ w584435 p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) : v795985 p x := fun r c => by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := U.w368920
  haveI : Fact p.Prime := ⟨w.1⟩
  haveI := w.2.2.1
  have ker : RingHom.ker (MvPolynomial.map (σ := Fin m) (mk (w584435 p W))) = w584435 p (MvPolynomial (Fin m) W) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : (w584435 p (MvPolynomial (Fin m) W)).IsPrime := ker ▸ RingHom.ker_isPrime _
  haveI := CharP.quotient W p fun u => w.2.2.1.ne_top (Ideal.span_singleton_eq_top.2 u)
  haveI := RingHom.ker_isPrime (w693447 (p := p) x)
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((w519701 f1 (Q := RingHom.ker (w693447 x)) fun a u => ?_).le
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 c) : w693447 x (mk _ r) = 0)))
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  have e : ((w693447 x).comp f).comp (MvPolynomial.map (Int.castRingHom _)) = (g.comp (mk _)).comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [g2, f2, k]
  have := ker.ge (Ideal.Quotient.eq_zero_iff_mem.1 ((injective_iff_map_eq_zero g).1 (w805016 g1) _
    ((DFunLike.congr_fun e a).symm.trans u)))
  rw [RingHom.mem_ker, MvPolynomial.map_map, Subsingleton.elim ((mk (w584435 p W)).comp _)
    ((ZMod.castHom dvd_rfl (W ⧸ w584435 p W)).comp (Int.castRingHom _)), ← MvPolynomial.map_map] at this
  rw [(injective_iff_map_eq_zero _).1 (MvPolynomial.map_injective _ (RingHom.injective _)) _ this]
  exact zero_mem _
theorem w620623 (ex : w870515) (el : w760503) {π} (a : w954675 U V π) (s : v795985 p π) (C : Subring R) (c : C.subtype.Etale) (y : R →+* V.S ⧸ w584435 p V.S)
    (h : ∀ r ∈ C, ∃ u, y r = mk _ (π u)) : ∃ (T : w798693 p W m) (τ : U.S →+* T.S) (l : T.S →+* V.S), w954675 U T τ ∧ l.comp τ = π ∧
      (∀ r, ∃ v, y r = mk _ (l v)) ∧ ∀ Z : Subring (V.S ⧸ w584435 p V.S), (∀ u, mk _ (π u) ∈ Z) → (∀ r, y r ∈ Z) → ∀ v, mk _ (l v) ∈ Z := by
  obtain ⟨χ, hχ⟩ := v236714 s (y.comp C.subtype) fun r => h r.1 r.2
  letI := χ.toAlgebra
  letI := (y.comp C.subtype).toAlgebra
  haveI : Algebra.Etale C R := c
  have w368920 : (algebraMap (U.S ⧸ w584435 p U.S) ((U.S ⧸ w584435 p U.S) ⊗[C] R)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨B, _, i, q, w747348, w583709, w462446, w810668⟩ := ex p U.S _ _ U.pad.1 w368920
  let M := Algebra.TensorProduct.productMap (R := C) ⟨w693447 π, DFunLike.congr_fun hχ⟩ ⟨y, fun _ => rfl⟩
  have hM : ∀ u r, M (u ⊗ₜ r) = w693447 π u * y r := fun _ _ => rfl
  obtain ⟨l, ⟨l1, w079641⟩, -⟩ := el p U.S B V.S i w.1 w747348 (w345127 w368920 w583709 w462446 w810668) _ V.pad.2 (Ideal.mem_span_singleton_self _) π
    (M.toRingHom.comp q) (by
      rw [RingHom.comp_assoc, w810668]
      exact RingHom.ext fun u => (hM (mk _ u) 1).trans (by rw [map_one, mul_one]; rfl))
  have w166225 : ∀ v, mk _ (l v) = M (q v) := DFunLike.congr_fun l1
  refine ⟨U.up i w747348 (w345127 w368920 w583709 w462446 w810668), i, l, ⟨rfl, fun _ => rfl⟩, w079641, fun r => (w583709 (1 ⊗ₜ r)).imp fun v e =>
    ((w166225 v).trans (by rw [e, hM, map_one, one_mul])).symm, fun Z w617143 w020316 v => (congrArg (· ∈ Z) (w166225 v)).mpr ?_⟩
  generalize q v = t
  induction t with
  | tmul u r => obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u; exact mul_mem (w617143 u) (w020316 r)
  | add u v a b => rw [map_add]; exact add_mem a b
omit w
theorem w278648 {t : Fin m → R} (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ w584435 p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) :
    w377851 p (MvPolynomial.eval₂Hom (Int.castRingHom R) t) := by
  obtain ⟨f, f1, f2⟩ := h
  let ε := (Ideal.quotEquivOfEq (show w584435 p (MvPolynomial (Fin m) ℤ) = RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective))
  exact ⟨f.comp ε.toRingHom, RingHom.Etale.respectsIso.2 f ε f1, MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
    show f (MvPolynomial.map (Int.castRingHom (ZMod p)) (.X i)) = mk _ (MvPolynomial.eval₂Hom _ t (.X i))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', f2]⟩

variable {n l m' : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {R' : Type} [CommRing R'] {θ : A →+* B} {g : w427199 n A}
theorem w174811 {a : w151962 n m R} {b : w151962 n m' R'} (i : Function.Injective θ) {d : w927134 A} {d' : w927134 B} (k : ∀ f, d' (θ f) = θ (d f)) {x y}
    (h : w373940 H a b d' (θ.comp x) (θ.comp y) (g.map θ)) : w373940 H a b d x y g := Matrix.map_injective i (by
  have s : ∀ {m : ℕ} (c : Fin m → A) (v : Fin m → w295602 n A), θ ∘ (∑ j, c j • v j) = ∑ j, θ (c j) • θ ∘ v j := fun c v =>
    funext fun r => by simp
  simp only [w373940, RingHom.comp_apply, k] at h
  simp only [Matrix.map_add _ (map_add θ), Matrix.map_mul, ← w600122, s]
  rwa [show (g.map d).map θ = (g.map θ).map d' from Matrix.ext fun _ _ => (k _).symm])
theorem w329596 (G : w380013.w559729.w161820 H μ A) (i : Function.Injective θ) (h : v298013 H.L (g.map θ)) : v298013 H.L g :=
  ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (x := (gᵀ * w825663 H.L A).det) (by
    rw [← det_mul, show gᵀ * w825663 H.L A * g = w825663 H.L A from Matrix.map_injective i (by
      simp only [Matrix.map_mul, w367697, transpose_map]; exact L.w954675.w825663 h.2 (mul_nonsing_inv _ (w141970 h.1)))]
    exact G.k)), fun x => Matrix.map_injective i (by simp only [Matrix.map_mul, ← w600122, ← w045393]; exact h.2 _)⟩

end w581521.w556393.w579530
