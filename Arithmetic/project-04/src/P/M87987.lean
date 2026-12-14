import P.M85983
import P.M05427

set_option autoImplicit false
noncomputable section
namespace w803620.w301416
open Filter MvPolynomial Set IntermediateField
open scoped Pointwise

theorem w680777 {F E ν κ : Type} [Field F] [IsAlgClosed F] [Field E] [Algebra F E] [Finite ν] {y : ν → E} {e : κ → ν}
    (b : IsTranscendenceBasis F (y ∘ e)) : ∃ h : MvPolynomial κ F, h ≠ 0 ∧ ∀ u : κ → F, aeval u h ≠ 0 →
      ∃ x : ν → F, x ∘ e = u ∧ ∀ P : MvPolynomial ν F, aeval y P = 0 → aeval x P = 0 := by
  have := b.isAlgebraic
  obtain ⟨h, h0, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin F (range (y ∘ e))) (finite_range y).toFinset
  replace hi := fun i => hi (y i) ((Finite.mem_toFinset _).2 ⟨i, rfl⟩)
  obtain ⟨h, rfl⟩ := b.1.aevalEquiv.surjective h
  refine ⟨h, fun z => h0 (by rw [z, map_zero]), fun u u0 => ?_⟩
  obtain ⟨ψ, hψ⟩ := v129857 (B := integralClosure (Algebra.adjoin F (range (y ∘ e))) E)
    (fun a a' z => Subtype.ext (show (a : E) = a' from congrArg (integralClosure (Algebra.adjoin F (range (y ∘ e))) E).val z))
    ((aeval u).comp b.1.aevalEquiv.symm.toAlgHom)
  have e1 (P) : ψ (algebraMap _ _ (b.1.aevalEquiv P)) = aeval u P := (hψ _).trans (congrArg (aeval u) (b.1.aevalEquiv.symm_apply_apply P))
  refine ⟨fun i => ψ ⟨_, hi i⟩ / aeval u h, funext fun a => ?_, clear (ξ := Subtype.val) (τ := ⇑ψ) (fun Q z => ?_) fun i =>
    ⟨X ⟨_, hi i⟩, X (algebraMap _ _ (b.1.aevalEquiv h)), by rwa [aeval_X, e1], by rw [aeval_X, aeval_X]; exact mul_comm _ _,
      by rw [aeval_X, aeval_X, e1, div_mul_cancel₀ _ u0]⟩⟩
  · rw [Function.comp_apply, div_eq_iff u0, ← aeval_X (R := F) u a, ← map_mul, ← e1, mul_comm, map_mul]
    exact congrArg ψ (Subtype.ext (congrArg ((b.1.aevalEquiv h).1 * ·) ((b.1.algebraMap_aevalEquiv (X a)).trans (aeval_X _ a)).symm))
  · have := comp_aeval_apply id ((integralClosure (Algebra.adjoin F (range (y ∘ e))) E).val.restrictScalars F) Q
    exact (comp_aeval_apply id ψ Q).symm.trans (by rw [show aeval id Q = 0 from Subtype.ext (this.trans z), map_zero])

variable {k F G E σ : Type} [Field k] [Field F] [Field G] [Field E] {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G}

theorem w977758.div' (h : w977758 ϖ) (u v : ∀ n, B n) : ϖ u / ϖ v = ϖ fun n => u n / v n := by
  by_cases z : ϖ v = 0
  · rw [z, div_zero]
    exact ((h.ker _).2 (((h.ker v).1 z).mono fun n p => by rw [p, div_zero])).symm
  · rw [div_eq_iff z, ← map_mul, h.eq]
    exact (Ultrafilter.eventually_not.2 (mt (h.ker v).2 z)).mono fun n p => (div_mul_cancel₀ _ p).symm

theorem w992293 (ρ : E →+* G) [Fintype σ] [DecidableEq σ] {M : Matrix σ σ E} {M' : ∀ n, Matrix σ σ (B n)}
    (h : ∀ a b, ρ (M a b) = ϖ fun n => M' n a b) : ρ M.det = ϖ fun n => (M' n).det := by
  have : (fun n => (M' n).det) = (Matrix.of fun a b n => M' n a b).det :=
    funext fun n => ((Pi.evalRingHom B n).map_det (Matrix.of fun a b n => M' n a b)).symm
  rw [this, ϖ.map_det, ρ.map_det]
  exact congrArg Matrix.det (Matrix.ext fun a b => h a b)

theorem w977758.w385314 {π : (ℕ → k) →+* F} (l : w977758 π) {P : MvPolynomial σ (ℕ → k)} (h : MvPolynomial.map π P ≠ 0) :
    ∀ᶠ n in hyperfilter ℕ, MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) P ≠ 0 :=
  Ultrafilter.eventually_not.2 fun z => h (MvPolynomial.ext _ _ fun α => ((coeff_map _ _ α).trans ((l.ker _).2
    (z.mono fun n p => (coeff_map (Pi.evalRingHom (fun _ => k) n) P α).symm.trans (by simp [p])))).trans (by simp))

variable [∀ n, Algebra k (B n)] [Algebra F E]

variable (ϖ) in
def w943200 (ρ : E →+* G) (V : Submodule F E) (V' : ∀ n, Submodule k (B n)) : Prop := ∃ (A : Type) (_ : Fintype A) (a : A → E) (f : ∀ n, A → B n),
  V = Submodule.span F (range a) ∧ (∀ n, V' n = Submodule.span k (range (f n))) ∧ ∀ i, ρ (a i) = ϖ fun n => f n i

theorem w353355 {R A A' : Type} [Mul R] (a : A → R) (b : A' → R) : range a * range b = range fun p : A × A' => a p.1 * b p.2 := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩

section
variable {ρ : E →+* G} {V U : Submodule F E} {V' U' : ∀ n, Submodule k (B n)}
theorem w943200.v122109 {θ : E} {θ' : ∀ n, B n} (h : ρ θ = ϖ θ') : w943200 ϖ ρ (Submodule.span F {θ}) fun n => Submodule.span k {θ' n} :=
  ⟨Unit, inferInstance, fun _ => θ, fun n _ => θ' n, by rw [range_const], fun n => by beta_reduce; rw [range_const], fun _ => h⟩
theorem w943200.mul (p : w943200 ϖ ρ V V') (q : w943200 ϖ ρ U U') : w943200 ϖ ρ (V * U) fun n => V' n * U' n := by
  obtain ⟨A, _, a, f, rfl, p1, p2⟩ := p
  obtain ⟨A', _, a', f', rfl, w087246, w105579⟩ := q
  exact ⟨A × A', inferInstance, fun p => a p.1 * a' p.2, fun n p => f n p.1 * f' n p.2, by rw [Submodule.span_mul_span, w353355],
    fun n => by beta_reduce; rw [p1, w087246, Submodule.span_mul_span, w353355], fun i => by beta_reduce; rw [map_mul, p2, w105579, ← map_mul]; rfl⟩
theorem w943200.pow (p : w943200 ϖ ρ V V') (m : ℕ) : w943200 ϖ ρ (V ^ m) fun n => V' n ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero, Submodule.one_eq_span]
    exact w943200.v122109 ((map_one ρ).trans (map_one ϖ).symm)
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul p
end

variable {π : (ℕ → k) →+* F} (l : w977758 π) (w570789 : w977758 ϖ) (ρ : E →+* G)
  (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} {y : σ → E}
include l w570789 h

theorem w403997 {V U : Submodule F E} {V' U' : ∀ n, Submodule k (B n)} (p : w943200 ϖ ρ V V') (q : w943200 ϖ ρ U U') (le : V ≤ U) :
    ∀ᶠ n in hyperfilter ℕ, V' n ≤ U' n := by
  obtain ⟨A, _, a, f, rfl, p1, p2⟩ := p
  obtain ⟨A', _, a', f', rfl, w087246, w105579⟩ := q
  choose c hc using fun i : A => (Submodule.mem_span_range_iff_exists_fun F).1 (le (Submodule.subset_span (mem_range_self i)))
  choose g hg using fun i j => l.w069986 (c i j)
  have this (i : A) := (w570789.eq (fun n => f n i) (∑ j, (fun n => algebraMap k (B n) (g i j n)) * fun n => f' n j)).1 (by
    rw [← p2, ← hc, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, map_mul, map_mul, ← hg, h, w105579])
  filter_upwards [eventually_all.2 this] with n e
  rw [p1, w087246]
  refine Submodule.span_le.2 (range_subset_iff.2 fun i => (Submodule.mem_span_range_iff_exists_fun k).2 ⟨fun j => g i j n, ?_⟩)
  refine Eq.trans ?_ (e i).symm
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _

theorem w058326 (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) {a : E} (m : a ∈ adjoin F (range y)) {f : ∀ n, B n} (e : ρ a = ϖ f) :
    ∀ᶠ n in hyperfilter ℕ, f n ∈ adjoin k (range (ξ n)) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff F y a).1 m
  obtain ⟨r, rfl⟩ := map_surjective π l.w069986 r
  obtain ⟨s, rfl⟩ := map_surjective π l.w069986 s
  rw [map_div₀, w487973 ρ h hy, w487973 ρ h hy, w570789.div', w570789.eq] at e
  exact e.mono fun n p => (mem_adjoin_range_iff k _ _).2 ⟨_, _, p.symm⟩

theorem w565542 (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (i : ∀ᶠ n in hyperfilter ℕ, AlgebraicIndependent k (ξ n)) : AlgebraicIndependent F y := by
  refine algebraicIndependent_iff.2 fun P z => ?_
  obtain ⟨P, rfl⟩ := map_surjective π l.w069986 P
  by_contra c
  obtain ⟨n, p, q, r⟩ := (i.and ((l.w385314 c).and ((w570789.ker _).1 ((w487973 ρ h hy P).symm.trans ((map_eq_zero ρ).2 z))))).exists
  exact q (p.eq_zero_of_aeval_eq_zero _ r)

theorem w045520 [IsAlgClosed k] [Finite σ] {κ : Type} [Finite κ] (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤)
    (pt : ∀ x : ℕ → σ → k, (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) →
      ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0)
    {e : κ → σ} (b : IsTranscendenceBasis F (y ∘ e)) : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e) := by
  have := l.v417229
  have al (j) : ∀ᶠ n in hyperfilter ℕ, ¬ AlgebraicIndependent k fun o : Option κ => o.elim (ξ n j) (ξ n ∘ e) :=
    Ultrafilter.eventually_not.2 fun z => (AlgebraicIndependent.option_iff.1 (w565542 l w570789 ρ h (y := fun o : Option κ => o.elim (y j) (y ∘ e))
      (fun o => by cases o <;> exact hy _) z)).2 (b.isAlgebraic.1 _)
  have ind : ∀ᶠ n in hyperfilter ℕ, AlgebraicIndependent k (ξ n ∘ e) := by
    by_contra z
    obtain ⟨H, H0, hH⟩ := w680777 b
    obtain ⟨H, rfl⟩ := map_surjective π l.w069986 H
    have : ∀ᶠ n in hyperfilter ℕ, ∃ u : κ → k, aeval u (MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) H) ≠ 0 ∧
        ∃ Q : MvPolynomial κ k, aeval (ξ n ∘ e) Q = 0 ∧ aeval u Q ≠ 0 := by
      filter_upwards [Ultrafilter.eventually_not.2 z, l.w385314 H0] with n p q
      by_contra! c
      refine p (algebraicIndependent_iff.2 fun Q r => (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_)).resolve_left q)
      rw [map_mul, map_zero]
      exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun s => c u s Q r)
    obtain ⟨u, hu⟩ := this.choice
    obtain ⟨x, x1, w838305⟩ := hH (fun a => π fun n => u n a) fun z => by
      obtain ⟨n, p, q⟩ := (hu.and ((l.ker _).1 ((w487973 (B := fun _ => k) (ϖ := π) (π := π) (RingHom.id F) (fun _ => rfl) (z := u)
        (y := fun a => π fun n => u n a) (fun _ => rfl) H).symm.trans z))).exists
      exact p.1 q
    choose x' hx using fun i => l.w069986 (x i)
    obtain rfl : (fun i => π (x' i)) = x := funext hx
    obtain ⟨n, ⟨-, Q, w087246, w105579⟩, p, r⟩ := (hu.and ((pt (fun n i => x' i n) w838305).and
      (eventually_all.2 fun a => (l.eq (x' (e a)) fun n => u n a).1 (congrFun x1 a)))).exists
    exact w105579 (by rw [← show (fun i => x' i n) ∘ e = u n from funext r, ← aeval_rename]; exact p _ ((aeval_rename _ _ _).trans w087246))
  filter_upwards [ind, eventually_all.2 al] with n p q using w533037 (top n) p q

theorem w675950 [Algebra F G] (hρ : ∀ c, algebraMap F G c = ρ (algebraMap F E c)) (D : ∀ n, Derivation k (B n) (B n)) :
    ∃ Δ : Derivation F G G, ∀ f, Δ (ϖ f) = ϖ fun n => D n (f n) := by
  choose s hs using w570789.w069986
  have e (f) : (ϖ fun n => D n (s (ϖ f) n)) = ϖ fun n => D n (f n) :=
    (w570789.eq _ _).2 (((w570789.eq _ _).1 (hs (ϖ f))).mono fun n p => congrArg (D n) p)
  refine ⟨.mk' ⟨⟨fun g => ϖ fun n => D n (s g n), fun a b => ?_⟩, fun c a => ?_⟩ fun a b => ?_, e⟩
  · obtain ⟨a, rfl⟩ := w570789.w069986 a
    obtain ⟨b, rfl⟩ := w570789.w069986 b
    rw [← map_add ϖ a b, e (a + b), e a, e b, ← map_add]
    exact congrArg ϖ (funext fun n => map_add (D n) (a n) (b n))
  · obtain ⟨a, rfl⟩ := w570789.w069986 a
    obtain ⟨c, rfl⟩ := l.w069986 c
    simp only [Algebra.smul_def, RingHom.id_apply, hρ, h]
    rw [← map_mul ϖ _ a, e a, e, ← map_mul]
    exact congrArg ϖ (funext fun n => by simp)
  · obtain ⟨a, rfl⟩ := w570789.w069986 a
    obtain ⟨b, rfl⟩ := w570789.w069986 b
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [← map_mul ϖ a b, e (a * b), e a, e b, ← map_mul, ← map_mul, ← map_add]
    exact congrArg ϖ (funext fun n => by simp)

theorem w457789 {Q ι : Type} [Field Q] [Finite ι] [Finite σ] [Algebra Q k] [Algebra Q F] (hq : ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r)
    (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) {T : Set (MvPolynomial (ι ⊕ σ) Q)} {c : ℕ → ι → k} (g : ∀ n, w997872 (v034202 (c n) '' T) (ξ n)) :
    w997872 (v034202 (fun i => π fun n => c n i) '' T) y ∧ ∀ x : ℕ → σ → k,
      (∀ P : MvPolynomial σ F, aeval y P = 0 → aeval (fun i => π fun n => x n i) P = 0) →
        ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0 := by
  have r (x : ℕ → σ → k) (i) : RingHom.id F (Sum.elim (fun i => π fun n => c n i) (fun i => π fun n => x n i) i) =
      π fun n => Sum.elim (c n) (x n) i := by cases i <;> rfl
  have w807418 (x : ℕ → σ → k) (m : ∀ A ∈ v034202 (fun i => π fun n => c n i) '' T, aeval (fun i => π fun n => x n i) A = 0) :
      ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0 :=
    (l.fin (k := Q) (RingHom.id F) hq (r x)).mono fun n p P z => (g n P).1 z _ (forall_mem_image.2 fun A a =>
      (w902159 _ _ A).trans (p A ((w902159 _ _ A).symm.trans (m _ ⟨A, a, rfl⟩))))
  have gp : w997872 (v034202 (fun i => π fun n => c n i) '' T) y := fun P => by
    refine ⟨fun z x m => ?_, fun m => by_contra fun z => ?_⟩
    · choose x' hx using fun i => l.w069986 (x i)
      obtain rfl : (fun i => π (x' i)) = x := funext hx
      obtain ⟨P, rfl⟩ := map_surjective π l.w069986 P
      refine (w487973 (B := fun _ => k) (ϖ := π) (π := π) (RingHom.id F) (fun _ => rfl) (z := fun n i => x' i n)
        (y := fun i => π (x' i)) (fun _ => rfl) P).trans ((l.ker _).2 ?_)
      filter_upwards [w807418 (fun n i => x' i n) m, (w570789.ker _).1 ((w487973 ρ h hy P).symm.trans ((map_eq_zero ρ).2 z))] with n p q using p _ q
    · obtain ⟨x, x1, -, w862646⟩ := v279909 l w570789 ρ h (Y := fun n => {x | ∀ A ∈ v034202 (c n) '' T, aeval x A = 0}) g hy (fun _ => subset_rfl)
        (fun _ _ _ p => p) P z
      exact w862646 (m _ (forall_mem_image.2 fun A a => (w902159 _ _ A).trans ((l.w418405 (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq (r x) A).2
        (x1.mono fun n p => (w902159 _ _ A).symm.trans (p _ ⟨A, a, rfl⟩)))))
  exact ⟨gp, fun x m => w807418 x fun A a => m A ((gp A).2 fun _ p => p A a)⟩

end w803620.w301416
