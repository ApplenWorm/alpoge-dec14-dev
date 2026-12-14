import P.M96277
import P.M68198

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
theorem w858241 {f : A → ℂ} (hf : f ∈ F.w357546 θ) {a b : A} (h : w478944 (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  have : eval (θ b) P = s ^ k * eval (θ a) P := by rw [e]; exact w047994.w835049 hP (RingHom.id ℂ) s (θ a)
  simp [this, hs]
omit [Fintype κ] in
theorem w042137 {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1
theorem w418514 {W : Set A} (h : F.v556251 X (F.w357546 θ) W) {a b : A} (ha : a ∈ X) (hb : b ∈ X) (p : w478944 (θ a) (θ b)) :
    b ∈ W ↔ a ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, ha, hb, true_and]
  exact forall₂_congr fun f hf => w858241 (hT hf) p
omit [Fintype κ] in
theorem w906773 (x : κ → ℂ) : w478944 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
omit [Fintype κ] in
theorem w185545 {𝓕 : Set (A → ℂ)} {W : Set A} (s : W ⊆ X)
    (h : ∀ p ∈ X, p ∉ W → ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0) : F.v556251 X 𝓕 W :=
  ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, Set.ext fun p => ⟨fun m => ⟨s m, fun _ hf => hf.2 p m⟩, fun m =>
    by_contra fun n => let ⟨f, a, b, c⟩ := h p m.1 n; c (m.2 f ⟨a, b⟩)⟩⟩
omit [Fintype κ] in
theorem w756166 {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.v556251 X 𝓕 W) {p : A} (hp : p ∈ X) (n : p ∉ W) :
    ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  by_contra c
  exact n ⟨hp, fun f hf => by_contra fun z => c ⟨f, hT hf, fun q hq => hq.2 f hf, z⟩⟩
theorem v288850 (ne : ∀ p ∈ X, θ p ≠ 0) {p : A} (hp : p ∈ X) : F.v556251 X (F.w357546 θ) {q ∈ X | w478944 (θ p) (θ q)} := by
  refine w185545 (fun _ h => h.1) fun q hq n => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne p hp)
  have : ∃ j, θ p i * θ q j - θ p j * θ q i ≠ 0 := by
    by_contra c
    push Not at c
    have e : θ q = (θ q i / θ p i) • θ p := funext fun j => by
      have h0 : θ p i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination c j
    exact n ⟨hq, _, fun z => ne q hq (by rw [e, z, zero_smul]), e⟩
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨1, C (θ p i) * MvPolynomial.X j - C (θ p j) * MvPolynomial.X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun _ => trivial, rfl⟩, ?_, by simpa using hj⟩
  rintro t ⟨-, s, -, e⟩
  simp [e]; ring
theorem w749296 {a : A → A} (m : ∀ p ∈ X, a p ∈ X) (ζ : κ → ℂ) (π : κ → κ)
    (h : ∀ p ∈ X, w478944 (fun k => ζ k * θ p (π k)) (θ (a p))) {W : Set A} (c : F.v556251 X (F.w357546 θ) W) :
    F.v556251 X (F.w357546 θ) {p ∈ X | a p ∈ W} := by
  refine w185545 (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := w756166 c (m p hp) fun h => n ⟨hp, h⟩
  have e : ∀ q ∈ X, eval (θ (a q)) P = 0 ↔ eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = 0 := by
    intro q hq
    obtain ⟨s, hs, e⟩ := h q hq
    have e1 : eval (θ (a q)) P = s ^ k * eval (fun k => ζ k * θ q (π k)) P := by
      rw [e]; exact w047994.w835049 hP (RingHom.id ℂ) s _
    have e2 : eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = eval (fun k => ζ k * θ q (π k)) P := by
      rw [eval₂_comp_left, eval, coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext c; simp
    simp [e1, e2, hs]
  exact ⟨_, ⟨1 * k, _, hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _,
    fun _ => trivial, rfl⟩, fun q hq => (e q hq.1).1 (z _ hq.2), fun h => nz ((e p hp).2 h)⟩
end

section
variable {A A' κ : Type} [Fintype κ] {X : Set A} (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A')
def up (W : Set A) : Set A' := {T ∈ X' | ∃ p ∈ W, w478944 (θ (σ p)) (θ T)}
variable {X' θ σ}
omit [Fintype κ] in
theorem v105279 (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.v556251 X' (F.w357546 θ) W') :
    F.v556251 X (F.w357546 fun p => θ (σ p)) {p ∈ X | σ p ∈ W'} := by
  refine w185545 (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := w756166 c (m p hp) fun h => n ⟨hp, h⟩
  exact ⟨_, ⟨k, P, hP, fun _ => trivial, rfl⟩, fun q hq => z _ hq.2, nz⟩
theorem w744000 (m : ∀ p ∈ X, σ p ∈ X') {W : Set A} (c : F.v556251 X (F.w357546 fun p => θ (σ p)) W) {p : A} (hp : p ∈ X) :
    σ p ∈ up X' θ σ W ↔ p ∈ W :=
  ⟨fun ⟨_, _, hq, h⟩ => (w418514 c (w042137 c hq) hp h).2 hq, fun h => ⟨m p hp, p, h, w906773 _⟩⟩
theorem v467137 (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.v556251 X' (F.w357546 θ) W') (s : W' ⊆ up X' θ σ X) :
    up X' θ σ {p ∈ X | σ p ∈ W'} = W' :=
  Set.ext fun T => ⟨fun ⟨a, p, hp, h⟩ => (w418514 c (m p hp.1) a h).2 hp.2, fun h =>
    let ⟨a, p, hp, e⟩ := s h; ⟨a, p, ⟨hp, (w418514 c (m p hp) a e).1 h⟩, e⟩⟩
theorem w594651 (w234395 : F.v556251 X' (F.w357546 θ) (up X' θ σ X)) {W : Set A}
    (c : F.v556251 X (F.w357546 fun p => θ (σ p)) W) : F.v556251 X' (F.w357546 θ) (up X' θ σ W) := by
  refine w185545 (fun _ h => h.1) fun T hT n => ?_
  by_cases h : T ∈ up X' θ σ X
  · obtain ⟨-, p, hp, e⟩ := h
    obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := w756166 c hp fun h => n ⟨hT, p, h, e⟩
    have m : (fun T => eval (θ T) P) ∈ F.w357546 θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
    exact ⟨_, m, fun _ ⟨_, q, hq, e⟩ => (w858241 m e).2 (z q hq), fun h => nz ((w858241 m e).1 h)⟩
  · obtain ⟨f, hf, z, nz⟩ := w756166 w234395 hT h
    exact ⟨f, hf, fun q ⟨a, p, hp, e⟩ => z q ⟨a, p, w042137 c hp, e⟩, nz⟩

theorem fin (n1 : F.w966260) (w570428 : F.v461021) (w303567 : F.w513889) (w705934 : F.w537396) (tr : w925875) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {w203621 : Set A' → Prop} {w272102 : Set (A → ℂ)} {w610511 : Set A → Prop} {R : A → A → Prop} {N : ℕ}
    (no : F.w937705 X' (F.w357546 θ)) (w415444 : F.w755641 X' (F.w357546 θ) w203621) (op : F.w485932 X' (F.w357546 θ) w203621)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : w203621 (up X' θ σ X))
    (w492105 : F.dim X' (F.w357546 θ) (up X' θ σ X) = N)
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.v556251 X' (F.w357546 θ) W → F.v556251 X (F.w357546 fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (w379032 : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, w478944 (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, w478944 (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ w272102, F.v556251 X (F.w357546 fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.w357546 θ, ∃ f ∈ w272102, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, w610511 S ↔ ∃ D ∈ 𝒟, S = v954721 R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, w203621 S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    w924622 X w272102 w610511 R N := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, w478944 (θ (σ p)) (θ (σ q)) → w478944 (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((w418514 (mv γ hγ _ (v288850 ne u)) hp hq e).2 ⟨hp, u, w906773 _⟩).2.2
  have w234395 := (w415444.1 _ sY).1
  have w766565 : ∀ 𝓕 : Set (A → ℂ), F.v556251 X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have w141970 : ∀ W, F.v556251 X (F.w357546 fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (w744000 m c h.1).1 h.2, fun h => ⟨w042137 c h, (w744000 m c (w042137 c h)).2 h⟩⟩
  have w204465 : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  obtain ⟨w619632, w139427, w108214, op₁⟩ := tr A A' X (F.w357546 fun p => θ (σ p))
    (fun S => F.v556251 X (F.w357546 fun p => θ (σ p)) S ∧ w203621 (up X' θ σ S)) X' _ w203621 (up X' θ σ) no w415444 ⟨w766565 _, sY⟩
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨w594651 w234395 c, w204465 W (w042137 c)⟩, fun W c W₁ c₁ e => by rw [← w141970 W c, e, w141970 W₁ c₁],
      fun W' c => ⟨_, v105279 m c.1, v467137 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := v105279 m (no.union _ _ (w594651 w234395 c) (w594651 w234395 c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [w141970 W c, w141970 W₁ c₁] at this)
    (by simpa using v105279 m no.empty) (fun _ => Iff.rfl)
  have w136914 : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, v954721 R W = F.v609327 a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have w833695 : ∀ W ⊆ X, W ⊆ F.v609327 a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, w605166, w379032⟩ := w379032
  have w344057 : ∀ W, F.v556251 X (F.w357546 fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.v556251 X (F.w357546 fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(w605166.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := w379032 γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (w042137 c hp)
        have v := (w136914 _ he p (w042137 c hp)).2
        exact ⟨_, (w418514 c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (w418514 c (w042137 c hp) (am _ he _ (w042137 c hp)) (z _ (w042137 c hp))).2 hp, k p (w042137 c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (w594651 w234395 c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (w042137 c hq), by rw [(w136914 γ hγ q (w042137 c hq)).1]; exact (w744000 m c (w042137 c hq)).2 hq⟩
      · exact fun h => ⟨_, (w744000 m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (w136914 γ hγ p h.1).2⟩
  have w622782 : ∀ W, F.v556251 X w272102 W ↔ F.v556251 X (F.w357546 fun p => θ (σ p)) W ∧ F.v609327 a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨w185545 (w042137 c) fun p hp n => ?_, Set.Subset.antisymm ?_ (w833695 W (w042137 c))⟩
      · obtain ⟨f, hf, z, nz⟩ := w756166 c hp n
        obtain ⟨h, x, y, w⟩ := w756166 (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨w042137 c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine w185545 (w042137 c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((w303567 A κ X _).1 W c).2.2
        (((w605166.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (w136914 γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.w357546 θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (w042137 c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (w042137 c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := w379032 _ (Γ.inv_mem hγ)
      have := (w858241 mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have w537118 : ∀ D ⊆ X, F.v609327 a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.v609327 a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, w906773 _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  obtain ⟨w777929, -, w139426, w396222, w341734⟩ := w705934 A G a Γ X _ w272102
    (fun S => F.v556251 X (F.w357546 fun p => θ (σ p)) S ∧ w203621 (up X' θ σ S)) w610511 w619632 ac w344057 w622782
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (w204465 S (w042137 c))).1 s
      have c' := (w344057 S c).2 γ hγ
      refine ⟨c', (s1 _ (w204465 _ (w042137 c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((w744000 m c (w042137 c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (w042137 c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (w744000 m c u).1 (e.symm.subset ⟨m p u, p, hp, w906773 _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (w204465 D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨v105279 m (w415444.1 _ s).1, by rwa [v467137 m (w415444.1 _ s).1 (w204465 D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, w537118 D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (w204465 S (w042137 c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← w537118 D (dX D hD).1, ← e', w141970 S c]⟩⟩) w139427
  have w737203 := w341734 (op₁ fun V h _ => op V h)
  refine ⟨⟨fun p hp => ?_, fun W c => (hs W (w042137 c)).trans ((w622782 W).1 c).2, w396222.1, ?_, w396222.2⟩, w737203,
    w570428 A X w272102 w610511 w777929 w396222 w737203⟩
  · have sp := Set.singleton_subset_iff.2 hp
    rw [hs _ sp]
    have c := v288850 (θ := fun p => θ (σ p)) (fun q h => ne _ (m q h)) hp
    refine ⟨(w622782 _).2 ⟨?_, Set.Subset.antisymm ?_ (w833695 _ ?_)⟩, ⟨p, w833695 _ sp rfl⟩, fun Y Z w093081 w684624 h => ?_⟩
    · convert ((n1 A X _ w619632).2.2.1 _ (w344057 _ c).1 (by rintro _ ⟨γ, x, rfl⟩; exact (w344057 _ c).2 γ x)).1 using 1
      rw [← w537118 _ sp]
      ext q
      constructor
      · rintro ⟨γ, x, t, ⟨y, -, _, rfl, z⟩, e⟩
        exact ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e.symm⟩
      · rintro ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e⟩
        exact ⟨γ, x, t, ⟨y, m t y, p, rfl, z⟩, e.symm⟩
    · rintro _ ⟨γ, x, _, ⟨δ, y, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ * δ, Γ.mul_mem x y, _, rfl, (((ac _ hp).2 δ y).2 γ x).symm⟩
    · rintro _ ⟨γ, x, _, rfl, rfl⟩; exact am γ x _ hp
    · have k : ∀ Y, F.v556251 X w272102 Y → p ∈ Y → F.v609327 a Γ {p} ⊆ Y := fun Y c h q ⟨γ, x, t, y, e⟩ =>
        ((w622782 Y).1 c).2.subset ⟨γ, x, t, y ▸ h, e⟩
      exact (h (w833695 _ sp rfl)).imp (k Y w093081) (k Z w684624)
  · have := ((n1 A' X' _ no).2.2.2.2 _ (w415444.1 _ sY)).1
    rw [w492105, ← w108214, ← w139426] at this
    exact this
end

end w228282.v542856
