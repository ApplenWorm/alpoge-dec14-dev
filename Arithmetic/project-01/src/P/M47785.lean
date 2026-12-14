import P.M89655
import P.M28844

set_option autoImplicit false
noncomputable section
namespace w675311.C.w459039
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852 w675311.E
attribute [local irreducible] w309431 w193074 w418122 w063846 w568236 v838904

variable (K : w032377) {Γ : w632472} {V A B I : Γ.α → Type} [∀ a, w707904 (V a)] [∀ a, w707904 (A a)] [∀ a, w707904 (B a)] [∀ a, w707904 (I a)] [∀ a, Fintype (V a)]
  (t : w568236 Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem w269440 {f : ∀ a, MvPolynomial (V a) ℂ} (hf : w309431 Γ f) (hx : w295602 Γ x) {w : ∀ a, V a → ℂ} (hw : w295602 Γ w) :
    w193074 Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  w735868.v940888 K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    v665522 K (w130823 K (x := fun b => x (σ b)) (w864074 K m t) (w590837 K (w864074 K m t) (w462872 K m hf) hi) (w119351 K m hx)) (w191004 K m hw hi)

theorem v401834 {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : w309431 (Γ.w899098 fun a => V a × A a) fun z => h z.1 z.2)
    (hM : w309431 (Γ.w899098 fun a => A a × B a) fun z => M z.1 z.2) (hE : w417231 Γ E) (hm : w417231 Γ m) (hx : w295602 Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : w063846 Γ u)
    (hu' : w063846 Γ u') (hκ : w063846 Γ κ) : w193074 Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := w857491 K (w156992 K hx (w714907 K hu').1) hE
  have a2 := w130823 K (x := x) t (w255218.w318146 K (G := h) hh hu) hx
  have a3 := w130823 K (x := x) t (w255218.w318146 K (G := M) hM (w237790 K (w714907 K hu').2 hκ)) hx
  exact v665522 K (v665522 K a1 a2) (w857491 K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (w563421 : w568236 Γ A) (w144969 : w568236 Γ B) (w204303 : w568236 Γ I)

include w563421 w144969 in
theorem w733344 (s : v568754 Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : w309431 (Γ.w899098 fun a => V a × A a) fun z => h z.1 z.2) (hM : w309431 (Γ.w899098 fun a => A a × B a) fun z => M z.1 z.2) (hE : w417231 Γ E) (hm : w417231 Γ m) {u : ∀ a, V a × A a} (hu : w063846 Γ u) :
    w418122 Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine w465623 K (w917920 K (w917920 K t w563421) w144969) fun Δ σ n v w573381 => ?_
  refine w255218.w536034 K (w864074 K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := v879687 K n n'
  have k := fun u u' hu hu' => v401834 K (w864074 K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (w255218.w076372 K c (G := h) hh) (w255218.w076372 K c (G := M) hM)
    (w408590 K c hE) (w408590 K c hm) hx (u := u) (u' := u') hu hu' (w184345 K n' (w714907 K w573381).2 :)
  exact eq K (k _ _ (w184345 K c hu :) (w184345 K n' (w714907 K w573381).1 :)) (k _ _ (w184345 K n' (w714907 K w573381).1 :) (w184345 K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : w309431 (Γ.w899098 I) fun z => g z.1 z.2) (hx : w295602 Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : w295602 Γ fun a (u : B a × V a) => w a u.1 u.2)
include w144969 w204303 hg hx hw

theorem v075571 : w418122 Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine w465623 K w144969 fun Δ σ n b hb => ?_
  refine w465623 K (w864074 K n w204303) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := v879687 K n n'
  exact eq K (w269440 K (w864074 K c t) (x := fun z => x (σ (τ z))) (w255218.w837989 K c (G := g) hg hj) (w119351 K c hx) (w735868.row K c (g := w) hw (w184345 K n' hb :))) (v356603 K Θ)

theorem v857391 : w418122 Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine w691979 K w204303 fun Δ σ n c hc => v825352 K (eq K ?_ (v356603 K Δ)) (v825352 K ?_ ?_)
  · refine w735868.v940888 K (w864074 K n w204303) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := v879687 K n n'
    exact v665522 K (w191004 K n' hc hi) (w130823 K (x := fun z => x (σ (τ z))) (w864074 K k t) (w255218.w837989 K k (G := g) hg hi) (w119351 K k hx))
  · refine w465623 K (w864074 K n w144969) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (v356603 K Θ)
    have k := v879687 K n n'
    refine w735868.v940888 K (w864074 K k w204303) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := v879687 K k n''
    exact v665522 K (w191004 K (v879687 K n' n'') hc hi) (w269440 K (w864074 K k' t) (x := fun z => x (σ (τ (ρ z)))) (w255218.w837989 K k' (G := g) hg hi) (w119351 K k' hx)
      (w735868.row K k' (g := w) hw (w184345 K n'' hb :)))
  · exact v694194 (w465623 K (w864074 K n w204303) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (w191004 K n' hc hi) (v356603 K Θ)) fun _ => funext_iff

omit hx hw in
include w563421 in
theorem ex (s : v568754 Γ S) {U : Γ.α → Type} [∀ a, w707904 (U a)] [∀ a, Fintype (U a)] (w410407 : w568236 Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : w309431 (Γ.w899098 fun a => A a × U a) fun z => h z.1 z.2) : w418122 Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine w139685 K t fun Δ σ n x hx => ?_
  refine w255218.w596062 K (w864074 K n w410407) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := v879687 K n n'
  refine w735868.w790841 K (w864074 K k t) (w864074 K k w144969) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := v879687 K k n''
  have w944199 : w295602 Λ fun z => x (τ (ρ z)) := (w119351 K (v879687 K n' n'') hx :)
  have p := w735868.w794211 K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (w255218.w837989 K (v879687 K k' o) (G := h) hh (w237790 K hi (w184345 K (v879687 K n'' o) hu :) :) :)
  exact w464246 K (v509008 K (w864074 K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) w944199) (w464246 K
    (v075571 K (w864074 K k' t) (w864074 K k' w144969) (w864074 K k' w204303) (g := fun z => g (σ (τ (ρ z)))) (w255218.w076372 K k' (G := g) hg) w944199 hw)
    (v857391 K (w864074 K k' t) (w864074 K k' w144969) (w864074 K k' w563421) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p w944199 hw))
end w675311.C.w459039
