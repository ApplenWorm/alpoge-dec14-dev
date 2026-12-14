import P.M95339
import P.M86822
import P.M63582

namespace w242173.K

open MvPolynomial w217432

abbrev w048350 : Type := integralClosure ℤ w340002

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {J : Type}
  [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {U : Set E} {f : ∀ j, E → ι j → ℂ}

theorem w025982 {A : Type} [Field A] {σ : Type} [Finite σ] {α : Type} (e : A →+* ℂ)
    (p : α → σ → ℂ) (W : Set α) : ∃ S : Finset (MvPolynomial σ A), ∀ x : σ → ℂ,
      (∀ m ∈ S, eval₂ e x m = 0) ↔
        ∀ m : MvPolynomial σ A, (∀ a ∈ W, eval₂ e (p a) m = 0) → eval₂ e x m = 0 := by
  let I : Ideal (MvPolynomial σ A) :=
    { carrier := {m | ∀ a ∈ W, eval₂ e (p a) m = 0}
      add_mem' := fun {a b} ha hb u hu => by rw [eval₂_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c m hm u hu => by rw [smul_eq_mul, eval₂_mul, hm u hu, mul_zero] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  refine ⟨S, fun x => ⟨fun h m hm => ?_, fun h m hm => h m ?_⟩⟩
  · have : I ≤ RingHom.ker (eval₂Hom e x) := by
      rw [← hS]
      exact Submodule.span_le.2 fun m hm => h m hm
    exact this hm
  · have : m ∈ I := hS ▸ Submodule.subset_span hm
    exact this

theorem w249605 {F Ω σ β : Type} [Field F] [Field Ω] [Algebra F Ω] (B : Module.Basis β F Ω)
    (m : MvPolynomial σ Ω) : ∃ g : β →₀ MvPolynomial σ F, ∀ x : σ → Ω,
      eval x m = g.sum fun b p => eval₂ (algebraMap F Ω) x p * B b := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨(B.repr a).mapRange (monomial d) (by simp), fun x => ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp), eval_monomial]
    conv_lhs => rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    beta_reduce
    rw [eval₂_monomial, Algebra.smul_def]
    ring
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨g', hg'⟩ := hq
    refine ⟨g + g', fun x => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [eval₂_add, add_mul]), map_add, hg, hg']

theorem w576292 {F Ω σ : Type} [Field F] [Field Ω] (e : F →+* Ω) (m : MvPolynomial σ Ω) :
    ∃ S : Finset (MvPolynomial σ F), (∀ x : σ → Ω, (∀ p ∈ S, eval₂ e x p = 0) → eval x m = 0) ∧
      ∀ w : σ → F, eval (fun i => e (w i)) m = 0 → ∀ p ∈ S, eval w p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace F Ω
  obtain ⟨g, hg⟩ := w249605 B m
  refine ⟨g.support.image g, fun x hx => ?_, fun w hw p hp => ?_⟩
  · rw [hg]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := hx _ (Finset.mem_image_of_mem g hb)
    exact mul_eq_zero_of_left this _
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    refine linearIndependent_iff'.1 B.linearIndependent g.support (fun b => eval w (g b)) ?_ b hb
    rw [← hw, hg]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact eval₂_comp e w (g b)

theorem w956041 {σ : Type} (m : MvPolynomial σ w340002) : ∃ (N : ℤ) (m' : MvPolynomial σ w048350),
    N ≠ 0 ∧ map (algebraMap w048350 w340002) m' = C (N : w340002) * m := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    have ha : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a)
    obtain ⟨N, hN, hi⟩ := ha.exists_integral_multiple
    refine ⟨N, monomial d ⟨N • a, hi⟩, hN, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    exact zsmul_eq_mul a N
  | add p q hp hq =>
    obtain ⟨N, m, hN, hm⟩ := hp
    obtain ⟨N', m', hN', hm'⟩ := hq
    refine ⟨N * N', C (N' : w048350) * m + C (N : w048350) * m', mul_ne_zero hN hN', ?_⟩
    simp only [map_add, map_mul, hm, hm', map_intCast, Int.cast_mul]
    ring

theorem w213382 {σ : Type} {A : Type} [CommRing A] (e : A →+* ℂ) {g : σ → E → ℂ}
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U) (m : MvPolynomial σ A) :
    AnalyticOnNhd ℂ (fun u => eval₂ e (fun i => g i u) m) U := by
  induction m using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hg i)

omit [∀ j, Fintype (ι j)] in
theorem w804323 [DecidableEq J] (P : ∀ j, ι j → ℂ) (x : ∀ j, ι j) (j : J) (i : ι j) :
    ∏ k, P k (Function.update x j i k) = P j i * ∏ k ∈ Finset.univ.erase j, P k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [FiniteDimensional ℂ E] [Fintype J] in
theorem w674686 {j : J} (h : AnalyticOnNhd ℂ (f j) U) (i : ι j) :
    AnalyticOnNhd ℂ (fun u => f j u i) U :=
  fun u hu => analyticAt_pi_iff.1 (h u hu) i

theorem w645002 [DecidableEq J] (h : v144735 U f) :
    Cone U fun u (x : ∀ j, ι j) => ∏ j, f j u (x j) where
  isOpen := h.isOpen
  conn := h.conn
  w464246 := fun u hu => analyticAt_pi_iff.2 fun x =>
    Finset.analyticAt_fun_prod _ fun j _ => w674686 (h.w464246 j) _ u hu
  ne := fun u hu h0 => by
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    exact Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
  w115587 := by
    obtain ⟨K, hK, hU, hc⟩ := h.w115587
    refine ⟨K, hK, hU, fun u hu => ?_⟩
    obtain ⟨k, hk, hc⟩ := hc u hu
    choose c hc using hc
    refine ⟨k, hk, ∏ j, c j, funext fun x => ?_⟩
    simp [hc, Finset.prod_mul_distrib]
  w729444 := fun u hu t c hc => by
    refine h.w729444 u hu t fun j => ?_
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    set g : E → ℂ := fun u => ∏ k ∈ Finset.univ.erase j, f k u (x k) with hg
    have hg0 : g u ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have hgd : DifferentiableAt ℂ g u :=
      (Finset.analyticAt_fun_prod _ fun k _ => w674686 (h.w464246 k) _ u hu).differentiableAt
    have hF : ∀ y : ∀ j, ι j, DifferentiableAt ℂ (fun u => ∏ j, f j u (y j)) u := fun y =>
      (Finset.analyticAt_fun_prod _ fun k _ => w674686 (h.w464246 k) _ u hu).differentiableAt
    have hf : ∀ i, DifferentiableAt ℂ (fun u => f j u i) u := fun i =>
      (w674686 (h.w464246 j) i u hu).differentiableAt
    refine ⟨c - fderiv ℂ g u t / g u, funext fun i => ?_⟩
    have h1 := congrFun hc (Function.update x j i)
    rw [fderiv_pi hF] at h1
    simp only [ContinuousLinearMap.pi_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (fun u => ∏ k, f k u (Function.update x j i k)) = fun u => f j u i * g u :=
      funext fun u => w804323 (fun k => f k u) x j i
    have h3 := w804323 (fun k => f k u) x j i
    have h4 : fderiv ℂ (f j) u t i = fderiv ℂ (fun u => f j u i) u t := by
      have := fderiv_pi hf
      exact congrFun (congrArg (fun L : E →L[ℂ] ι j → ℂ => L t) this) i
    rw [h2, h3, fderiv_fun_mul (hf i) hgd] at h1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    rw [h4, Pi.smul_apply, smul_eq_mul]
    change _ = c * (_ * g u) at h1
    field_simp
    linear_combination h1

theorem v144735.w407061 (h : v144735 U f) : ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ),
    ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w619142 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  classical
  obtain ⟨S, hS⟩ := w025982 (RingHom.id ℂ)
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  refine ⟨S, fun P hP => ⟨fun hM => ?_, ?_⟩⟩
  · choose x hx using fun j => Function.ne_iff.1 (hP j)
    have w573381 : (fun y : ∀ j, ι j => ∏ j, P j (y j)) ≠ 0 := fun h0 =>
      Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
    have key : ∀ (z : (Σ j, ι j) → ℂ) (Q : MvPolynomial (∀ j, ι j) ℂ),
        eval₂ (RingHom.id ℂ) z (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q) =
          eval (fun y => ∏ j, z ⟨j, y j⟩) Q := fun z Q => by
      have := eval₂Hom_bind₁ (RingHom.id ℂ) z (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q
      simp only [map_prod, eval₂Hom_X'] at this
      exact this
    obtain ⟨u, hu, c, hc⟩ := (w645002 h).w407061 w573381 fun Q hQ => by
      have := (hS _).1 (hM fun _ => 1) (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q)
        fun a ha => by
          rw [key, ← hQ a.1 ha (∏ j, a.2 j)]
          congr 2
          funext y
          simp [Finset.prod_mul_distrib]
      rw [key] at this
      simpa using this
    refine ⟨u, hu, fun j => ⟨c * (∏ k ∈ Finset.univ.erase j, f k u (x k)) /
      ∏ k ∈ Finset.univ.erase j, P k (x k), funext fun i => ?_⟩⟩
    have h0 : ∏ k ∈ Finset.univ.erase j, P k (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have h1 := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [w804323 P, w804323 fun k => f k u] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h1
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

theorem v144735.w916092 {K : Type} [Fintype K] {κ : K → Type} [∀ k, Fintype (κ k)]
    {g : ∀ k, E → κ k → ℂ} (h : v144735 U g) (w464246 : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0) (w115587 : ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ u ∈ U, ∃ x ∈ C,
      (∀ j, ∃ c : ℂ, f j u = c • f j x) ∧ ∀ k, ∃ c : ℂ, g k u = c • g k x) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w619142 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  let _ : ∀ x : J ⊕ K, Fintype (Sum.elim ι κ x) := fun x =>
    Sum.rec (motive := fun x => Fintype (Sum.elim ι κ x)) (fun j => inferInstanceAs (Fintype (ι j)))
      (fun k => inferInstanceAs (Fintype (κ k))) x
  have H : v144735 U (Sum.rec (motive := fun x => E → Sum.elim ι κ x → ℂ) f g) :=
    { isOpen := h.isOpen
      conn := h.conn
      w464246 := fun x => by
        cases x with
        | inl j => exact w464246 j
        | inr k => exact h.w464246 k
      ne := fun u hu x => by
        cases x with
        | inl j => exact ne u hu j
        | inr k => exact h.ne u hu k
      w115587 := by
        obtain ⟨C, hC, hU, hc⟩ := w115587
        refine ⟨C, hC, hU, fun u hu => ?_⟩
        obtain ⟨y, hy, h1, h2⟩ := hc u hu
        refine ⟨y, hy, fun x => ?_⟩
        cases x with
        | inl j => exact h1 j
        | inr k => exact h2 k
      w729444 := fun u hu t ht => h.w729444 u hu t fun k => ht (.inr k) }
  obtain ⟨S, hS⟩ := H.w407061
  obtain ⟨S', hS'⟩ := w619142.elim S
  refine ⟨S', fun P hP => ?_⟩
  rw [hS' ℂ (RingHom.id ℂ) P]
  constructor
  · rintro ⟨Q, hQ, hM⟩
    obtain ⟨u, hu, hc⟩ := (hS _ fun x => by
      cases x with
      | inl j => exact hP j
      | inr k => exact hQ k).1 hM
    exact ⟨u, hu, fun j => hc (.inl j)⟩
  · rintro ⟨u, hu, hc⟩
    refine ⟨fun k => g k u, h.ne u hu, (hS _ fun x => ?_).2 ⟨u, hu, fun x => ?_⟩⟩
    · cases x with
      | inl j => exact hP j
      | inr k => exact h.ne u hu k
    · cases x with
      | inl j => exact hc j
      | inr k => exact ⟨1, (one_smul ℂ (g k u)).symm⟩

theorem w619142.v784864 (w464246 : ∀ j, AnalyticOnNhd ℂ (f j) U) (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0)
    {S : Finset (MvPolynomial (Σ j, ι j) ℂ)} (h : ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w619142 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u))
    (e : w340002 →+* ℂ) {T : Set E} (hT : T ⊆ U)
    (hd : ∀ g : E → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ T, g u = 0) → ∀ u ∈ U, g u = 0)
    (ha : ∀ u ∈ T, ∀ j, ∃ (c : ℂ) (w : ι j → w340002), f j u = c • fun i => e (w i)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) w048350), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w619142 (e.comp (algebraMap w048350 w340002)) S' P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  classical
  obtain ⟨S₀, hS⟩ := w025982 e
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  choose N r hN hr using fun m : MvPolynomial (Σ j, ι j) w340002 => w956041 m
  have w512847 : ∀ P : ∀ j, ι j → ℂ, w619142 (e.comp (algebraMap w048350 w340002)) (S₀.image r) P ↔ w619142 e S₀ P := by
    intro P
    refine forall_congr' fun c => ?_
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun m _ => ?_
    rw [← eval₂_map, hr, eval₂_mul, eval₂_C, map_intCast]
    simp [hN m]
  refine ⟨S₀.image r, fun P hP => ?_⟩
  rw [w512847]
  constructor
  · intro hM
    refine (h P hP).1 fun c m hm => ?_
    obtain ⟨R, hR, hR'⟩ := w576292 e m
    refine hR _ fun p hp => (hS _).1 (hM c) p fun a ha' => ?_
    refine hd _ (w213382 e (g := fun (x : Σ j, ι j) u => a.2 x.1 * f x.1 u x.2)
      (fun x => analyticOnNhd_const.mul (w674686 (w464246 x.1) x.2)) p) (fun u hu => ?_) a.1 ha'
    choose b w hw using ha u hu
    have hb : ∀ j, b j ≠ 0 := fun j h0 => ne u (hT hu) j (by rw [hw, h0, zero_smul])
    have h1 : w619142 (RingHom.id ℂ) S fun j => f j u :=
      (h _ (ne u (hT hu))).2 ⟨u, hT hu, fun j => ⟨1, (one_smul _ _).symm⟩⟩
    have h2 : w619142 (RingHom.id w340002) R w := fun d q hq => by
      refine hR' (fun x => d x.1 * w x.1 x.2) ?_ q hq
      have := h1 (fun j => e (d j) / b j) m hm
      rw [← this]
      change eval₂ (RingHom.id ℂ) _ m = _
      congr 1
      funext x
      have := hb x.1
      simp only [hw, Pi.smul_apply, smul_eq_mul, map_mul]
      field_simp
    have h3 := (w619142.map e).2 h2 (fun j => a.2 j * b j) p hp
    simpa [hw, mul_assoc] using h3
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

end w242173.K
