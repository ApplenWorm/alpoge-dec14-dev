import P.M50068
import P.M98250
import P.M88026

set_option autoImplicit false
noncomputable section
namespace w056784.v542856
open Matrix Complex w810138 MvPolynomial w228282 w228282.v542856
variable {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {θ : A' → κ → ℂ} {σ : A → A'}

section
variable {𝓕 : Set (A → ℂ)} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'} (h : K.w745139.v724991 X 𝓕 X' 𝓕' φ) {w203621 : Set A' → Prop}
include h
theorem w729533 {W S : Set A} (w333408 : F.v556251 X 𝓕 W) (cS : F.v556251 X 𝓕 S)
    (l : IsLeast {S' | w203621 S' ∧ φ W ⊆ S'} (φ S)) : IsLeast {S | (F.v556251 X 𝓕 S ∧ w203621 (φ S)) ∧ W ⊆ S} S :=
  ⟨⟨⟨cS, l.1.1⟩, K.w745139.v419109 h w333408 cS l.1.2⟩, fun _ x => K.w745139.v419109 h cS x.1.1 (l.2 ⟨x.1.2, K.w745139.mono h x.2⟩)⟩
theorem w776935 (no : F.w937705 X' 𝓕') (w415444 : F.w755641 X' 𝓕' w203621) (w619632 : F.w937705 X 𝓕)
    (w139427 : F.w755641 X 𝓕 fun S => F.v556251 X 𝓕 S ∧ w203621 (φ S)) (sY : w203621 (φ X)) {V W : Set A} (w246706 : F.v556251 X 𝓕 V)
    (o : F.w061664 X 𝓕 (fun S => F.v556251 X 𝓕 S ∧ w203621 (φ S)) V W) : F.w061664 X' 𝓕' w203621 (φ V) (φ W) := by
  have w309973 : ∀ W, F.w989219 X 𝓕 W →
      F.w316019 X' 𝓕' w203621 (φ W) = F.w316019 X 𝓕 (fun S => F.v556251 X 𝓕 S ∧ w203621 (φ S)) W := fun W s => by
    obtain ⟨S', l⟩ := w415444.2 _ ((K.w745139.v313736 h s.1).1 s)
    obtain ⟨S, c, rfl⟩ := K.w745139.v403300 h (w415444.1 _ l.1.1).1 (l.2 ⟨sY, (K.w745139.w373349 h s.1).2⟩)
    unfold F.w316019
    rw [K.w745139.w776991 no.bdd w415444.1 l, K.w745139.w776991 w619632.bdd w139427.1 (w729533 h s.1 c l), K.w745139.v896824 h c,
      K.w745139.v896824 h s.1]
  refine ⟨(K.w745139.v313736 h o.1.1).1 o.1, K.w745139.mono h o.2.1, fun W' x y z => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := K.w745139.v403300 h x.1 (z.trans (K.w745139.w373349 h w246706).2)
  have s := (K.w745139.v313736 h c).2 x
  rw [w309973 W o.1, w309973 W₁ s]
  exact o.2.2 W₁ s ((K.w745139.w953415 h o.1.1 c).2 y) (K.w745139.v419109 h c w246706 z)
end

def w771876 (X : Set A) (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A') (w203621 : Set A' → Prop) (w272102 : Set (A → ℂ))
    (w610511 : Set A → Prop) (R : A → A → Prop) (𝒟 : Set (Set A)) : Prop := ∀ V, F.v556251 X w272102 V →
  F.v556251 X (F.w357546 fun p => θ (σ p)) V ∧ ∀ W₀, F.w061664 X w272102 w610511 V W₀ →
    (∃ W', F.w061664 X' (F.w357546 θ) w203621 (up X' θ σ V) W' ∧ W₀ = v954721 R {p ∈ X | σ p ∈ W'} ∧ ∀ D ∈ 𝒟,
      IsLeast {S | w203621 S ∧ W' ⊆ S} (up X' θ σ D) → IsLeast {S | w610511 S ∧ W₀ ⊆ S} (v954721 R D)) ∧
    ∀ p ∈ W₀, ∃ W', F.w061664 X' (F.w357546 θ) w203621 (up X' θ σ V) W' ∧ σ p ∈ W' ∧ F.dim X' (F.w357546 θ) W' = F.dim X w272102 W₀

theorem w177024 (n1 : F.w966260) (w303567 : F.w513889) (tr : w925875) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {w203621 : Set A' → Prop} {w272102 : Set (A → ℂ)} {w610511 : Set A → Prop} {R : A → A → Prop}
    (no : F.w937705 X' (F.w357546 θ)) (w415444 : F.w755641 X' (F.w357546 θ) w203621)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : w203621 (up X' θ σ X))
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
    w771876 X X' θ σ w203621 w272102 w610511 R 𝒟 := by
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
  have hy : K.w745139.v724991 X (F.w357546 fun p => θ (σ p)) X' (F.w357546 θ) (up X' θ σ) := K.w745139.v724991.mk
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨w594651 w234395 c, w204465 W (w042137 c)⟩, fun W c W₁ c₁ e => by rw [← w141970 W c, e, w141970 W₁ c₁],
      fun W' c => ⟨_, v105279 m c.1, v467137 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := v105279 m (no.union _ _ (w594651 w234395 c) (w594651 w234395 c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [w141970 W c, w141970 W₁ c₁] at this)
    (by simpa using v105279 m no.empty) (w766565 _)
  obtain ⟨w619632, w139427, -, -⟩ := tr A A' X (F.w357546 fun p => θ (σ p))
    (fun S => F.v556251 X (F.w357546 fun p => θ (σ p)) S ∧ w203621 (up X' θ σ S)) X' _ w203621 (up X' θ σ) no w415444 ⟨w766565 _, sY⟩
    hy.U hy.e hy.B hy.Uc hy.c0 fun _ => Iff.rfl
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
  intro V w246706
  refine ⟨((w622782 V).1 w246706).1, fun W₀ o => ?_⟩
  obtain ⟨⟨W, w247127, w187560, w850106⟩, w392929⟩ := w299695.w035694.w085200
    (w060384 := fun S => F.v556251 X (F.w357546 fun p => θ (σ p)) S ∧ w203621 (up X' θ σ S)) (w203621 := w610511) w622782 n1 w619632 ac w344057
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
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← w537118 D (dX D hD).1, ← e', w141970 S c]⟩⟩) w139427 w246706 o
  have tr := fun W => w776935 hy no w415444 w619632 w139427 sY ((w622782 V).1 w246706).1 (W := W)
  refine ⟨⟨_, tr W w247127, by rw [w141970 W w247127.1.1, hs W (w042137 w247127.1.1), w187560], fun D hD h => ?_⟩, fun p hp => ?_⟩
  · have c := (w415444.1 _ h.1.1).1
    have e := v467137 m c (w204465 D (dX D hD).1)
    rw [hs D (dX D hD).1, ← w537118 D (dX D hD).1]
    exact w850106 _ (w729533 hy w247127.1.1 (v105279 m c) (by rwa [e]))
  · obtain ⟨W, x, y, z⟩ := w392929 p hp
    exact ⟨_, tr W x, (w744000 m x.1.1 (w042137 x.1.1 y)).2 y, (K.w745139.v896824 hy x.1.1).symm.trans z⟩
end w056784.v542856
