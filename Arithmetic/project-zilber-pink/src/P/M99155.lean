import P.M25585
import P.M53412

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729
open Lie (v298013)
open w692049 (w555103)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : w555103 n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : w427199 n A}

theorem w261511 {i : A →+* B} (h : Function.Injective i) (x : R →+* B) (u : ∀ r, x r ∈ i.range) : ∃ x' : R →+* A, i.comp x' = x :=
  let ε := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ q => h (congrArg Subtype.val q), i.rangeRestrict_surjective⟩
  ⟨ε.symm.toRingHom.comp (x.codRestrict _ u), RingHom.ext fun r => congrArg Subtype.val (ε.apply_symm_apply ⟨x r, u r⟩)⟩
theorem v176182 {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) (N : ℕ) : z.comp (φ ^ N) = (ψ ^ N : B →+* B).comp z := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, ← RingHom.comp_assoc, ih, RingHom.comp_assoc, e]; rfl
theorem w883372 {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) : (w684781 φ G Γ N).map z = w684781 ψ (G.map z) (Γ.map z) N := by
  rw [w684781, Matrix.map_mul]
  refine congrArg₂ _ (congrArg (fun f : A →+* B => Γ.map f) (v176182 e N)) (N.rec (Matrix.map_one _ (map_zero z) (map_one z)) fun N ih => ?_)
  rw [w072818, w072818, Matrix.map_mul, ← ih]
  exact congrArg (fun f : A →+* B => (w072818 φ G N).map f * G.map z) e
theorem w602036 (h : w697109 φ G G' g) : w684781 φ G (Γ * g) N = w684781 φ G' Γ N * g := by
  rw [w684781, w684781, Matrix.map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (N.rec ((mul_one _).trans (one_mul g).symm) fun N ih => ?_)
  rw [w072818, w072818, mul_assoc, h, ← mul_assoc _ (g.map φ), ← Matrix.map_mul, ← ih, Matrix.map_mul, mul_assoc,
    show φ ^ N.succ = φ.comp (φ ^ N) from pow_succ' φ N]
  rfl
theorem w920545 (d : w559729.w161820 H μ A) {f : A →+* B} (i : Function.Injective f) {g : w427199 n B} (a : v298013 H.L g) (e : Γ.map f = (p : B) ^ N • g) :
    w938593 p H ⊤ N Γ := by
  refine ⟨fun x => Matrix.map_injective i ?_, ⟨(w825663 H.L A)⁻¹ * (Γᵀ * w825663 H.L A), Matrix.map_injective i ?_⟩, fun _ _ _ => trivial⟩
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, ← w600122, ← w045393, e, smul_mulVec, L.w758509, smul_mul_assoc,
      mul_smul_comm, a.2, map_pow, map_natCast]
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, w769529 d.k, transpose_map, e, w367697, transpose_smul, smul_mul_assoc,
      mul_smul_comm, w771572 (v599770 a), nonsing_inv_mul_cancel_left _ _ (d.map f).k, mul_nonsing_inv _ (w141970 a.1), smul_smul,
      Matrix.map_one _ (map_zero f) (map_one f), map_pow, map_natCast, two_mul, pow_add, map_mul f]
theorem w897280 (h : w102026 p H μ ⊤ G) (f : A →+* B) : w102026 p H μ ⊤ (G.map f) :=
  let ⟨g, a, e⟩ := h
  ⟨g.map f, w179757 a f, by rw [e, Matrix.map_mul, w449680]⟩
theorem w170235 : Function.Injective (w603763 k) := IsFractionRing.injective _ _
theorem w177536 {f : R →+* LaurentSeries k} (h : ∀ r, f r ∈ (w603763 k).range) {v} (u : f.IsIntegralElem v) : v ∈ (w603763 k).range := by
  obtain ⟨g, rfl⟩ := w261511 w170235 f h
  exact IsIntegrallyClosed.isIntegral_iff.1 u.of_comp
theorem w481399 {f : PowerSeries k →+* PowerSeries k} (h : ∀ c, f (C c) = C c) (s) : constantCoeff (f s) = constantCoeff s := by
  have : constantCoeff (f X) = 0 := by_contra fun u => ((PowerSeries.isUnit_iff_constantCoeff.2
    (show IsUnit (constantCoeff (X - C (constantCoeff (f X)))) by simpa using u)).map (constantCoeff.comp f)).ne_zero (by simp [h])
  rw [s.eq_X_mul_shift_add_const]
  simp [h, this]
theorem w261992 (la : w789242) [IsAlgClosed k] {φ ψ} {i : O →+* S} (u : w733712 p φ ψ i) {ρ : O →+* LaurentSeries k} (s : Function.Surjective ρ)
    (z : RingHom.ker ρ = w584435 p O) : ∃ (ρ' : S →+* LaurentSeries k) (f : LaurentSeries k →+* LaurentSeries k), Function.Surjective ρ' ∧
      RingHom.ker ρ' = w584435 p S ∧ ρ'.comp i = f.comp ρ ∧ (∀ c, f (w603763 k (C c)) = w603763 k (C c)) ∧
        ∀ v, v ∈ (w603763 k).range ↔ (f.comp (w603763 k)).IsIntegralElem v := by
  obtain ⟨-, m, -, -, f, f1, f2⟩ := u
  let ε := (Ideal.quotEquivOfEq z.symm).trans (ρ.quotientKerEquivOfSurjective s)
  let := Ideal.Quotient.field (w584435 p S)
  let := (f.comp ε.symm.toRingHom).toAlgebra
  have : Algebra.Etale (LaurentSeries k) (S ⧸ w584435 p S) := RingHom.Etale.stableUnderComposition _ f (.of_bijective ε.symm.bijective) f1
  have := Algebra.FormallyUnramified.finite_of_free (LaurentSeries k) (S ⧸ w584435 p S)
  have := Algebra.FormallyUnramified.isSeparable (LaurentSeries k) (S ⧸ w584435 p S)
  obtain ⟨r, r1, r2⟩ := la k (S ⧸ w584435 p S)
  refine ⟨r.toRingHom.comp (mk _), r.toRingHom.comp (algebraMap _ _), r.surjective.comp mk_surjective,
    (RingHom.ker_comp_of_injective _ r.injective).trans Ideal.mk_ker, RingHom.ext fun a => congrArg r
      ((DFunLike.congr_fun f2 a).symm.trans (congrArg f (ε.symm_apply_apply (mk _ a)).symm)), r1, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := r.surjective v
  exact (r2 v).trans (RingHom.IsIntegralElem.map_iff (g := r.toRingHom) r.injective).symm
theorem w219048 (la : w789242) [IsAlgClosed k] {ψ χ} {i : O →+* S} {γ γ' : S →+* T} (u : w733712 p ψ χ γ) (e : γ.comp i = γ'.comp i)
    {ρ : O →+* LaurentSeries k} {ρ' : S →+* LaurentSeries k} {f : LaurentSeries k →+* LaurentSeries k} (s : Function.Surjective ρ)
    (s' : Function.Surjective ρ') (z : RingHom.ker ρ' = w584435 p S) (c : ρ'.comp i = f.comp ρ) (c1 : ∀ c, f (w603763 k (C c)) = w603763 k (C c))
    (c2 : ∀ v, v ∈ (w603763 k).range ↔ (f.comp (w603763 k)).IsIntegralElem v) {x : R →+* S} (h : w419489 ρ' x) {a b : Fin n → R}
    (q : (p : R) ∣ ∑ l, a l * b l - 1) : IsUnit (∑ l, γ (x (a l)) * γ' (x (b l))) := by
  obtain ⟨τ, g, -, t2, w823203, w748634, w874698⟩ := w261992 la u s' z
  obtain ⟨g', w673434⟩ := w581521.w380013.w726954.v236714 ρ' s' (τ.comp γ') fun r v => t2.ge (w581521.w568236.v011502 γ' (z.le v))
  have w105799 : g'.comp f = g.comp f := (RingHom.cancel_right s).1 (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← c, ← RingHom.comp_assoc _ _ g, ← w823203, RingHom.comp_assoc, e]
    exact RingHom.ext fun r => w673434 _)
  obtain ⟨y, hy⟩ := w261511 w170235 (ρ'.comp x) h
  obtain ⟨m, hm⟩ := w261511 w170235 (g.comp (w603763 k)) fun r => (w874698 _).2 (RingHom.isIntegralElem_map _)
  obtain ⟨m', hm'⟩ := w261511 w170235 (g'.comp (w603763 k)) fun r => w177536 (f := g'.comp (f.comp (w603763 k))) (fun r => by
    obtain ⟨v, w⟩ := (c2 _).2 (RingHom.isIntegralElem_map (x := r) _)
    exact ⟨m v, (DFunLike.congr_fun hm v).trans ((congrArg g w).trans (DFunLike.congr_fun w105799 _).symm)⟩) (((c2 _).1 ⟨r, rfl⟩).map g')
  have a1 := w481399 fun c => w170235 ((DFunLike.congr_fun hm (C c)).trans (w748634 c))
  have a2 := w481399 fun c => w170235 ((DFunLike.congr_fun hm' (C c)).trans ((congrArg g' (c1 c).symm).trans
    ((DFunLike.congr_fun w105799 _).trans ((congrArg g (c1 c)).trans (w748634 c)))))
  have w747348 : ∀ r, τ (γ (x r)) = w603763 k (m (y r)) := fun r => (DFunLike.congr_fun w823203 _).trans
    ((congrArg g (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm _).symm)
  have w583709 : ∀ r, τ (γ' (x r)) = w603763 k (m' (y r)) := fun r => (w673434 _).symm.trans
    ((congrArg g' (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm' _).symm)
  have w462446 := congrArg constantCoeff (w170235 ((DFunLike.congr_fun hy _).trans ((z.ge (mem_span_singleton.2 (w669836 x q))).trans (map_zero _).symm)))
  refine w113031 u.1 u.2.1 fun d => ?_
  have := RingHom.mem_ker.1 (t2.ge (mem_span_singleton.2 d))
  simp only [map_sum τ, map_mul τ, w747348, w583709, ← map_mul, ← map_sum, map_eq_zero_iff _ w170235] at this
  replace this := congrArg constantCoeff this
  simp only [map_sum, map_mul, map_sub, map_one, map_zero, a1, a2] at this w462446
  rw [this, zero_sub, neg_eq_zero] at w462446
  exact one_ne_zero w462446

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w739322 (w : w460388) (h : w590302 p O) (m : (w584435 p O).IsMaximal) (j : e.W →+* O) [IsDomain O] : CharZero (FractionRing O) :=
  charZero_of_injective_ringHom (f := (algebraMap O _).comp j) ((IsFractionRing.injective O _).comp
    (w992154 (w794719 (w788783 w e.toLoc).2.2.1 m.ne_top j) (w788783 w e.toLoc).2.1 h.1))
def w755360 : Prop := w632955 fun {D _ p _} e _ => w608355 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → w682678 e a j x → w419489 ρ x → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) →
    w102026 p e.H e.μ ⊤ G' → IsUnit (w644965 e.H e.μ G') → w300119 e N Γ₀ → w697109 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ w784683 D p 3, ∃ x' g G₂, w419489 ρ x' ∧
      v298013 e.H.L g ∧ w760293 e N a a' κ j x x' (g * w684781 φ G Γ₀ N) ∧ w394300 e a' φ x' G₂ ∧ w697109 φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem w758238 (w : w460388) (w410163 : w258687) (un : w494866) (la : w789242) (fb : w920562) (cm : w515952) (lw : w355945) (lt : w836032) (w794211 : w875007) (w292559 : w183076) (w951289 : v993865) (w603763 : w433442)
    (w210497 : w279018) (w510753 : w672629) (ch : w492923) (w357546 : w610366) (w615437 : w460411) (sp : w973852) : w755360 :=
  w722487 (toE (toP fb)) <| w722487 (toE (toP cm)) <| w722487 (toE (toP lw)) <| w722487 (toE lt) <| w722487 (toE (toP w794211)) <| w722487 w271724 <| w722487 w292559 <| w722487 w951289 <|
    w722487 w603763 <| w722487 w210497 <| w722487 w510753 <| w722487 ch <| w722487 w357546 <| w722487 w615437 <| w722487 sp <| w220504 fun D 𝒞 p _ e _ h3 _ sp _ w615437 _ w357546 _ ch _ w510753 _ w210497 _ w603763 _ w951289 _ w292559
      _ w113447 _ w794211 _ lt _ lw _ cm _ fb M w335936 a m O _ j φ o k _ _ ρ N x G G' Γ s z P w530770 ⟨w535676, la', F⟩ h wn h' w857745 c => by
  have o' := w765817 o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : w427199 _ T), w733712 p φ ψ i → v298013 e.H.L g → w938593 p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := v202846 u.1 u.2.1
    have := w739322 w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := w857745 (FractionRing T) ((algebraMap T _).comp i)
    exact w920545 (w113447 T u.1) (IsFractionRing.injective T _) (w939312 (v599770 (w951289 _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (w673894 u.1.2 c).map _) _ r r1)) (w179757 (v599770 q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, w652736, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := w210497 M w335936 a m O j φ x G (4 * N + 1) o' P ⟨w535676, la', F⟩ h
  replace F := ((w292559 _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((w292559 _ a m).2 _ l₀).1
  obtain ⟨⟨w198004, -⟩, -, w514551, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, w731638, -⟩, w969539⟩ := fb _ _ _ I.ok.1 T₀ w652736 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => w266029 w198004.1 (w514551 _)) g1 (w832757 w198004.1 g2) w652736 z₀ _ _ u₀.1 u₀.2.2.1 w731638
    (e1 ▸ w529939 F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, w087246, w105579, w358612, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.w836620 J (w788783 w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ w652736 z₀ G₁ u₀.1 u₀.2.2.1 w731638
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) w652736 N Z u _ _ u₀.self w087246 w105579 w358612 ((w303627 i₀).symm ▸ h'.map i₀)
    ⟨⟨(w969539 _ w731638).1, w897280 wn i₀⟩, up T₀ w652736 i₀ _ u₀ (w179757 (w860305 (v599770 w198004)) z₀).1, w051461 c1 (w957214 c u₀.2.2.2.1.symm)⟩
  rw [w602036 c1, ← w883372 u₀.2.2.2.1.symm, w769529 (w141970 w198004.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := w510753 N M w335936 a m J φ₀ I l₀ nb n ln ((w584435 p T₀).comap z₀) inferInstance
    (w581521.w568236.v011502 z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, w080042, -⟩ := un.1 p _ _ T₀ π₁ v387606 V₁.pad ((w410163 p _ _ J (w788783 w _)).1 _ _ S₁.2.2.1) w652736 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, w823203, w748634, w874698⟩ := w261992 la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have w694113 : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, w080042, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨w841755, w655860, hm, w412269, S⟩, rfl, w761905⟩ := ch N _ M w335936 a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := w530770 r
    rw [w694113, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun w823203 (x r)).trans (congrArg f hd.symm)]
    exact (w874698 _).2 (RingHom.isIntegralElem_map (f.comp (w556393.w603763 k)))
  obtain ⟨f1, -, w207706, -⟩ := w357546 M w335936 a m b w841755 N κ V _ _ _ S
  have w033666 : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.w403562, ← RingHom.comp_assoc π₁, w080042, RingHom.comp_assoc, ← e2]; rfl
  have a2 := w939312 (w179757 (v599770 w412269) v) (w860305 (w179757 (v599770 a₀) i))
  have w574061 : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (w684781 φ G Γ N).map (i.comp i₀) := by
    rw [w403903, ← hm.w403562, ← RingHom.comp_assoc π₁, w080042, show Matrix.map _ (i.comp i₀) = ((w684781 φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (w433939 (w179757 (v599770 w198004) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (w433939 (w179757 (v599770 a₀) i))]
    rfl
  have P₁ := ((w603763 _ N a m b w841755 κ _ _ _ _ _).2 f1).1 T v
  replace w207706 := w207706 T ψ v
  rw [w574061, show v.comp ((π.comp π₁).comp I.x) = _ from w694113] at P₁ w207706
  rw [w033666] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ w207706
  generalize v.comp y = y' at P₁ w207706 w761905
  generalize i.comp i₀ = ι at u' w823203 P₁ w207706
  have w842588 := w992154 (o'.v609327 u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), w733712 p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((w603763 _ N a m b w841755 κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((w603763 _ N a m b w841755 κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have w924294 := w433939 (w179757 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (w684781 φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') w924294, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M w335936 b w841755 T' ((γ.comp ι).comp j) d.1 _ (w459576 w655860 (w520097 h3 w655860))).2
    obtain ⟨w485701, w531433, -⟩ := d3 _ _ _ (w615437 M w335936 a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b w841755 b w841755 κ w655860 κ w655860 _ _ _ _
      ⟨_, l₀, w529939 F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (w303627 _).symm) (w939312 (w179757 a2 γ') (w860305 (w179757 a2 γ))).1.1
      A₀ A) (w219048 la d d' s t1 t2 w823203 w748634 w874698 w761905 d2) (v202846 d.1 d.2.1).toNontrivial
    exact ⟨w485701, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') w924294, w531433, one_mul]⟩
  obtain ⟨x', rfl⟩ := w261511 w842588 y' fun r => un.2 p O T φ ψ ι _ v387606 o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) v387606 o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ w207706
  obtain ⟨⟨w914706, lb⟩, w091031⟩ := w292559 _ b w841755
  obtain ⟨⟨G₂, w120277, -⟩, -⟩ := fb _ _ _ (w091031 _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, w841755, κ, w655860, x', of g₂, G₂, fun r => w177536 (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((w874698 _).1 ((DFunLike.congr_fun w823203 (x' r)) ▸ w761905 r))), ⟨w233487 o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective w842588 (by
      simp only [Matrix.map_mul, ← w600122, ← w045393, a2.1.2])⟩, ((w603763 _ N a m b w841755 κ O j x x' _).1 T ι).2.2 (o'.v609327 u') u'.1.1 P₁, ⟨_, lb, w120277⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (w794211 O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (w835229 (Λ := ⊤)).1, c⟩).1
  have d3 : w697109 φ G G₂ (of g₂ * w684781 φ G Γ N) := Matrix.map_injective w842588 (Matrix.map_mul.trans ((w207706 _ _ u'.1 u'.2.2.1
    ⟨_, l₀, w529939 F u'.2.2.2.1.symm⟩ ⟨_, lb, w529939 w120277 u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * w684781 φ G Γ N).map φ)).symm)))
  refine w766342 (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc]

theorem w795163 : w749978 := w220504 fun _ _ _ _ e _ _ => e.w369873.w561042
theorem w823946 : w989905 := w220504 fun _ _ _ _ e _ _ => e.w369873.w105194
theorem v034202 (w : w460388) (w603763 : w433442) (hc : w790947) (ex : w755360) (w615437 : w460411) (w590779 : w620168) : w600981 :=
  w722487 w603763 <| w722487 hc <| w722487 ex <| w722487 w615437 <| w722487 w590779 <| w220504 fun D 𝒞 p _ e _ _ _ w590779 _ w615437 _ ex _ hc _ w603763 => ⟨ex, w615437, w590779,
    fun M w335936 a m O _ j φ o N a' m' κ x x' Γ h => by
      have := v202846 o.1 o.2.2.2
      have := w739322 w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M w335936 a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((w603763 _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M w335936 a m a' m' N κ ξ w005195 Γ => ((hc M w335936 a m a' m' N κ).1 ξ w005195 Γ).1⟩

end w581521.w556393
