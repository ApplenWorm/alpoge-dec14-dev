import P.M48371
import P.M17061

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : w427199 n A}
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : w584435 p A ≤ (w584435 p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem w044465 (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ w584435 p A, f a = 0 := fun a g => by simpa [w584435, z] using pm f g
theorem w748126 : w377851 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem w972601 {i' : B →+* T} (h : w377851 p i) (h' : w377851 p i') : w377851 p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem v493584 (l : Lift p φ) (i : A →+* B) (x) : mk (w584435 p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem w397453 (el : w760503) (hp : p.Prime) (P : w590302 p B) (e : w377851 p i) (Q : w590302 p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (w584435 p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem w437747 (el : w760503) (hp : p.Prime) (P : w590302 p B) (e : w377851 p i) (Q : w590302 p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  w397453 el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (v493584 l' (RingHom.id T) (z x)).trans (v493584 l z x).symm)
theorem w914689 (el : w760503) (hp : p.Prime) (P : w590302 p B) (e : w377851 p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((w124499 hp w681699).comp (mk _))
    (RingHom.ext fun x => (v493584 l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : w870515) (P : w590302 p A) {f : A ⧸ w584435 p A →+* T} (e : f.Etale) (w379032 : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ w584435 p B), w590302 p B ∧ w377851 p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ w584435 p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have w039537 : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, w039537]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, w059297 i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp w379032).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, w039537⟩

structure w433119 (p : ℕ) (H : w555103 n l) (Λ : w476069.v574918 l) (φ : A →+* A) (u : w427199 n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : w427199 n B) :
    Prop where
  pad : w590302 p B
  w368920 : w377851 p i
  fin : i.Finite
  w384715 : Lift p ψ
  w067924 : ψ.comp i = i.comp φ
  aut : w231902 H Λ h
  one : w686899 p j h 1
  eq : w686899 p k (h.map ψ * u.map i) h
  w020667 : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, w590302 p T → Lift p χ → χ.comp y = y.comp φ → w231902 H Λ ε → w686899 p j ε 1 →
    w686899 p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ w686899 p k (h.map z) ε
theorem w823280 (f : A →+* B) : (1 : w427199 n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem w433119.comp (el : w760503) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : w433119 p H Λ φ u 0 k i ψ h) (b : w433119 p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : w433119 p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : w427199 n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, w972601 a.w368920 b.w368920, b.fin.comp a.fin, b.w384715, (congrArg (·.comp i) b.w067924).trans (congrArg i'.comp a.w067924),
    w939312 b.aut (w179757 a.aut _), w305214, t h' b.w067924 ▸ w942315 b.eq w655861, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.w020667 F f z
    obtain ⟨f, rfl, x'⟩ := b.w020667 F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, w020316⟩, w872534⟩ := a.un S χ y ε P l c v w305214 (w564936 k.le_succ w)
  have c' := w437747 el hp a.pad a.w368920 P a.w384715 l a.w067924 c
  have az := w179757 a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', w231902 H Λ ε' ∧ ε' * h.map z = ε := ⟨_, w939312 v (w860305 az), nonsing_inv_mul_cancel_right _ _ (w433939 az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨w223984, y2⟩, w619415⟩ := b.un S χ z ε P l c' v' (w102750 (w433939 az) (by rw [one_mul]; exact w839970 w020316)) (w102750 (w433939 az) w)
  refine ⟨z', ⟨congrArg (·.comp i) w223984, by rw [Matrix.map_mul]; exact w942315 y2 (w223984 ▸ w655861)⟩, fun w855427 ⟨x1, w838305⟩ => ?_⟩
  rw [Matrix.map_mul] at w838305
  have o := w942315 (w745825 b.one w855427) (w655861 (g := (h.map i').map w855427))
  rw [w823280, one_mul] at o
  obtain rfl : w855427.comp i' = z := w872534 _ ⟨x1, w861308 (w839970 o) (w564936 k.le_succ w838305)⟩
  exact w619415 _ ⟨rfl, w102750 (w433939 az) w838305⟩

def w419095 (p k c : ℕ) (v : w427199 n A) : w427199 n A := (c : A) • 1 + (p : A) ^ k • v
theorem w560864 (v : w427199 n A) (f : A →+* B) : (w419095 p k c v).map f = w419095 p k c (v.map f) := Matrix.ext fun a b => by
  simp [w419095, one_apply, apply_ite f]
theorem w528658 (r : IsRegular (p : A)) : w686899 p (k + 1) (w419095 p k c g) (w419095 p k c g') ↔ g.map (mk (w584435 p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [w419095, w419095, add_sub_add_left_eq_sub, ← smul_sub]
  exact (w393896 r).trans Ideal.Quotient.eq.symm
theorem rel (ex : w870515) (el : w760503) (hp : p.Prime) (γ : w753623 H A) (P : w590302 p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], w427199 n T → ι → w427199 n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : w427199 n A} (w916375 : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, w686899 p (k + 1) (w419095 p k c v * u.map y) (w419095 p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : w427199 n T), w753623 H T → w590302 p T →
      (w231902 H Λ ((w419095 p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (w584435 p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], w686899 p k 1 ((c : T) • (1 : w427199 n T)))
    (w020667 : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ w419095 p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : w427199 n B), w433119 p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, w368920, w379032, x0, e0, un⟩ := w495300 hp w681699 e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, w916375, w823280]) fun T _ y v => st T (y.comp (mk _)) v (w800181 w681699 y)
  obtain ⟨B, _, i, q, r, Q, et', w807285, sq, w168633, w039537⟩ := up ex P w368920 w379032
  obtain ⟨ψ, w968083, w488929⟩ := w914689 el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : w427199 n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have w972854 : v.map (mk (w584435 p B)) = (v.map q).map r := by rw [← w039537]; rfl
  obtain ⟨h, w877789, hh⟩ := w604658 (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [w972854, nat, x0, Matrix.map_zero _ (map_zero _)])
  have w219224 : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : w427199 n T}, w590302 p T → Lift p χ → w686899 p (k + 1) ε (w419095 p k c x) →
      (w686899 p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (w584435 p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := w861308 (w942315 (w560864 x χ ▸ w745825 a χ) w655861) (ms T y _)
    have : (x.map χ).map (mk (w584435 p T)) = (x.map (mk (w584435 p T))).map (· ^ p) := Matrix.ext fun _ _ => v493584 l (RingHom.id T) _
    rw [w538806, w538806.1 b, w538806.1 a, ← w538806, w528658 P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', w807285, w968083, w488929, w877789, w861308 (w564936 k.le_succ hh) (w861308 (w087842.2 ⟨v, rfl⟩) (w839970 (one B))),
    (w219224 i Q w968083 hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := w352397 (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← w168633, ← RingHom.comp_assoc, w039537, ← w972854] at this
  · obtain ⟨x, x1, w838305, w862646⟩ := w020667 F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (w044465 z y)) x x1 w838305
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, w168633, ← RingHom.comp_assoc, s1]; rfl,
      by rw [w391789 hh z, w560864]; exact (congrArg (w419095 p k c) s2).symm ▸ w862646⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = w419095 p k c x := w087842.1 (w861308 o (one T))
  obtain ⟨s, ⟨s1, s2⟩, w592866⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (w179757 a _)) ((w219224 y Q' l' w655861).1 b)
  obtain ⟨z, ⟨w617143, w020316⟩, w872534⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, w168633, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, w686899 p (k + 1) (h.map z) (w419095 p k c x) ↔ v.map ((mk (w584435 p T)).comp z) = x.map (mk _) := fun z => by
    rw [w538806, w538806.1 (w745825 hh z), ← w538806, w560864, w528658 Q'.1]; rfl
  refine ⟨z, ⟨w020316, (t z).2 (by rw [w617143]; exact s2)⟩, fun z' ⟨w223984, y2⟩ => w872534 _ ⟨?_, w223984⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (w584435 p T)).comp z' := by rw [RingHom.comp_assoc, w039537]; rfl
  rw [← m, w592866 ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← w168633, ← RingHom.comp_assoc, m, RingHom.comp_assoc, w223984]; rfl

end w581521.w556393.w570399
