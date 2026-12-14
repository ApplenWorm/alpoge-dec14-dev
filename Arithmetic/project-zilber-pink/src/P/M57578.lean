import P.M76441
import P.M99357
import P.M68198

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w380002
open Matrix Module MvPolynomial w581521.w063846
open w810138.F (w357546 w373349)
open w581521.L (w229411)
open w581521.v286093 (w828154 w529582 w898133)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem w290344 (h : f ∈ 𝓕) : w810138.F.v556251 X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem w368519 (h : w810138.F.v556251 X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem w028101 : w810138.F.v556251 X {f | w810138.F.v556251 X 𝓕 {x ∈ X | f x = 0}} = w810138.F.v556251 X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => w290344 (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (w473129 n)} {γ : w473129 n} {S S' : Set (w295602 n ℝ)}
theorem w107979 (γ : w473129 n) (x : w295602 n ℝ) : v089970 γ⁻¹ (v089970 γ x) = x := by rw [← v286093.w963817, inv_mul_cancel, v286093.v834731]
theorem w758089 (h : v089970 γ⁻¹ '' S = S') : v089970 γ '' S' = S := by rw [← h, ← L.w963817, mul_inv_cancel, L.v834731]
theorem w253176 (h : S ⊆ S') : w059429 Γ S ⊆ w059429 Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem w471515 (h : γ ∈ Γ) : w059429 Γ (v089970 γ '' S) = w059429 Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [v286093.w963817, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [v286093.w963817, w107979, e]⟩⟩
theorem w543474 (γ : w473129 n) (U : w508236 n) : finrank ℚ (U.map (w430843 γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.w619373 γ).1))).finrank_eq.symm
end

variable {D : w063846} {T : w494702 D} {σ : ℂ ≃+* ℂ} {x x' y y' : w295602 D.n ℝ} {u v : ℕ → w427199 D.n ℤ} {M N : ℕ} {γ : w473129 D.n}
  {U V : w508236 D.n} {B W : Set (w295602 D.n ℝ)}
theorem v905798 (h : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ := (((w229411 D M).1 γ).1 h).1
theorem w912113 (d : M ∣ N) : D.w499190 N ≤ D.w499190 M := Subgroup.closure_mono fun _ h => ⟨h.1, w825642 d h.2⟩
theorem w439826 (m : T.w180751 σ y y' u) (k : T.w202300 σ v N x x') : T.w202300 σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, w917721 (T.wf _ _ _ _ k).2.2.1 (w125699 (T.wf _ _ _ _ m).2.2.1)⟩
theorem w142210 (m : T.w180751 σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.w202300 σ u M x x') : T.w202300 σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, w917721 ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (w917721 (w825642 d c) (w125699 ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem w896693 (h : v568754.w049370 D 1 (D.w499190 M)) (S : Set (w295602 D.n ℝ)) :
    {Z | ∃ γ ∈ D.w499190 3, Z = w059429 (D.w499190 M) (v089970 γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.w499190 1 ⧸ (D.w499190 M).subgroupOf (D.w499190 1) => w059429 (D.w499190 M) (v089970 q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.w499190 M).subgroupOf (D.w499190 1)) ⟨γ⁻¹, inv_mem (w912113 (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.w499190 1 => w059429 (D.w499190 M) (v089970 z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.w963817, w471515 (inv_mem δ.2)]
theorem v738330 (hB : B ⊆ D.X) (ne : x ∈ B) (w403806 : D.w346320 B) {𝒞 : Set (Set (w295602 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, w810138.F.v556251 D.X D.w414667 Y) (w511153 : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.w750543 f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := w511153 m; a Y c x d
  clear w511153
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, w085608, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (w085608 Z l x m) _⟩,
      fun k => (w403806 f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : v132643) (m : T.w180751 σ y y' u)
include m0 m
theorem v037707 : ∃ u', T.w180751 σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.w202300 σ u N) = T.w202300 σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem w069986 (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.w202300 σ u M x x' :=
  let ⟨_, a, b⟩ := v037707 m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem w683642 (p : 0 < M) (d : 3 ∣ M) (w : w059429 (D.w499190 M) W = W) (r : T.w202300 σ u M x x') : x ∈ W ↔ x' ∈ w373349 (T.w202300 σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (w253176 (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (w828154 _ _ rfl)))⟩
end

open Classical in
theorem w033404 (tr : w810138.F.w975152) (w095070 : w288750) (m0 : v132643) : w756489 := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := w095070 D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.w180751 σ y y' u → ∀ f : _ → ℂ, w810138.F.v556251 D.X (w357546 θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      w810138.F.v556251 D.X (w357546 θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.w202300 σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => w683642 m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize w373349 (T.w202300 σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @w368519 _ _ _ _ c x
  obtain ⟨u', m', e⟩ := v037707 m0 m
  have := (tr _ D.X {f | w810138.F.v556251 D.X (w357546 θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => w069986 m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [w810138.F.v043199, w810138.F.w989219, w028101] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem v224228 {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, w810138.w478944 (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, w810138.w047994.w835049 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem v452230 (w095070 : w288750) (m0 : v132643) : v739701 := by
  intro D C M σ y y' u p d m W w
  have z := w095070 D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ w357546 (C.θ M) | ∃ f ∈ S, ∀ x x', (w964141 C).w202300 σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := w069986 m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := v224228 σ A h1
  have e := fun x x' (r : (w964141 C).w202300 σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem w905775 (base : w006228) (w095070 : w288750) (alg : w655437) (w599009 : F.w997614) (w331580 : F.w410663) (idx : v568754.w950072) (m0 : v132643) : w790561 := by
  intro D T σ x' x u U y B co m hn hx' hB w403806 h
  obtain ⟨u', m', fl⟩ := v037707 m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.w499190 3, Y = v089970 γ '' D.v460018 U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.w202300 σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := w810138.w047994.w913018 (((w331580 D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, v905798 a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.w202300 σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (w142210 m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n w143865
  have p := Nat.mul_pos three_pos w143865
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.w499190 3, w056596 D (3 * n) (w059429 (D.w499190 (3 * n)) (v089970 γ '' D.v460018 U y)) := fun γ a =>
    let ⟨c, e, _⟩ := v286093.v159054 w229411 w599009 (v905798 a) hn
    e ▸ (w095070 D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := v738330 hB hx' w403806 ((w896693 ((idx D).1 _ p) (D.v460018 U y)).image
    (w373349 (T.w202300 σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (w439826 m r')).1 (w828154 _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, w828154 _ _ ⟨z, c, v286093.w963817 δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (w683642 m0 m' p d (cl γ a).2 ⟨u', m', w608540⟩).2 (s hx')
  rw [← w471515 a', ← L.w963817, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (w912113 d a') a, rfl, L.w963817 δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, w142210 m p (dvd_mul_left n 3) ⟨_, w107979 ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (w912113 d a₂))).1,
    (one_mul (u (3 * n))).subst (w587449 (((w229411 D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem w550517 (base : w006228) (w095070 : w288750) (w548667 : v286093) (alg : w655437) (w485162 : F.w814132) (w590779 : F.w078834) (hx : v568754.w444342) (m0 : v132643) (tr : w756489)
    (w905775 : w790561) (w383179 : w998768) : w930921 := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := v037707 m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have w977970 := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at w977970
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, w579066⟩, w511153, w403806, w109547, mono⟩ := w548667 D 3 _ θ 𝒯 three_pos dvd_rfl b _ w977970
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (w290344 hh)
  obtain ⟨⟨S, s1, s2⟩, w624511⟩ := (w095070 D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, w617143, w020316⟩ : ∃ f ∈ S, ∃ z ∈ D.v460018 U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact w579066 ((e w t r).2 (w624511.subset (w253176 (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, w802905, w538570⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := w590779 D U y₀ O ht.1 w802905 ⟨z, (w538570.subset ⟨w020316, w617143.1⟩).1, w617143⟩
  obtain ⟨x'', r⟩ := w069986 m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ w373349 (flip (T.w202300 σ u₀ 3)) (w059429 (D.w499190 3) (D.v460018 U y₀)) := ⟨x, w828154 _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := w511153 x'' k fun h0 => (w538570.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨w368519 w977970.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [w107979] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, w995028⟩ := w905775 D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (w368519 w977970.1)) w403806 fun b k =>
    (hB k).imp fun _ => And.imp_right (w439826 m₂)
  rw [w758089 (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, w107979])), ← w898133 hg.1.2] at w995028
  exact ⟨U', x', x, _, (w109547 x' hx').1, hg, m₂, w383179 D T σ x' x _ U U' B m₂ (((w485162 D U y₀).2 ht).1 x hg.1) (w898133 hg.1.2 ▸ hg :)
    hx' w995028 (w109547 x' hx').1 mono, (w977970.2.2 _ _ (alg U' x' (w109547 x' hx').1.1).1.1 (w290344 hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨w368519 w977970.1 a, z⟩) fun z => .inl (w253176 (w109547 x' hx').2 (w511153 t a z))).resolve_right fun s => w579066 (s hw).2⟩

end w581521.w234091.w380002
