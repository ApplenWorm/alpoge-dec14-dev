import P.M87842
import P.M86607
import P.M76979
import P.M88269
import P.M75325
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : w427199 n A}
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N : ℕ} {κ : w427199 D.n (w119390 p)} {A B : Type} [CommRing A] [CommRing B]
variable (e) in
structure w003883 : Prop extends w484388 e where
  W : w403676 p e.H e.μ ⊤
  w619158 : w942839
  w902978 : w491688 (rfl : w452787 = w386815 (w185926 := _) (Sₜ := _) _) e
  w470041 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : w427199 _ B), w590302 p B → Lift p φ → w351772 p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (w644965 e.H e.μ G) → IsUnit (w644965 e.H e.μ G') → ∃ Z, w135607 e.H e.μ ⊤ Z ∧ w925180 e.H e.μ (ex e.H ((p : B) • Z) * w684781 φ G Γ N)
  w754461 : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : w413510 m e.W →+* w413510 m e.W) G₁ w315772 Γ, w090729 p φ ψ →
    w676963 p e.H e.μ ⊤ ψ G G' γ G₁ w315772 Γ → Pair p e.H e.μ ⊤ ψ N G₁ w315772 Γ
theorem w033130 (k : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w484388) (W : w251587) (w603763 : w300258) (cp : w942839) : w386815 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) w003883 := w581521.w380013.X.w386815.up ( (k.v873474 (W.v873474 (w386815.v873474 (w310123 W w603763) ((w919610 w615942).v873474 (w919610 (w741141 w603763)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.w518100 a).2.2 m ψ _ _ _ w b).1⟩)
namespace w003883
open w581521.w380013.w559729.w965268
variable (J : w003883 e)
include J
theorem w261425 {b h G G'} (w : e.w696482 ⊤ b h G) (w' : e.w696482 ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.w763547 w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem v978183 (ok : w473265 e) (c : L.Coprime p) {a a' : w933418.w289150 e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ w784683 D p 3) {j : e.W →+* A} {φ : A →+* A} (t : w043594 e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : w590302 p B) (l : Lift p ψ) (s : v795985 p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (w207706 : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (w644965 e.H e.μ G)) (u' : IsUnit (w644965 e.H e.μ G')) (F : w773156 a ψ G x k)
    (F' : w773156 a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : w758121 a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * w684781 ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    w758121 a a' N κ i x x' (k'⁻¹ * w684781 ψ G Γ N * k) := by
  obtain ⟨w456038, w475049, G₁, b, c₁⟩ := w838122.1 F
  obtain ⟨k1', w119288, w315772, b', c₁'⟩ := w838122.1 F'
  have E := J.w113447 P
  have q := E.w123412 pr
  obtain ⟨Z, z, f⟩ := J.w470041 B ψ N G G' Γ P l (fun v d => s v (w240083 t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * w684781 ψ G Γ N * k) P.1 (v511422 P) k1' w119288 z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (w433939 k1'), ← mul_assoc]; exact w318516 f w475049)
  exact J.w902978 ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ w315772 _ Y P l s bi f1 f2 w207706 b b'
    (w811678 E.w P c₁ (J.w717462 ha P l b) (w433939 w456038) w475049 u) ⟨⟨J.w717462 ha P l b, J.w717462 ha' P l b'⟩, w175277 (w860305 k1') q.up w456038,
      w040872 c₁ (w040872 q.w067924 (w665366 c₁' (w433939 k1')))⟩ y g h
theorem w409571 {a : w933418.w289150 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : w682062 e.toLoc) {φ₂ : w413510 2 e.W →+* w413510 2 e.W} (w : w090729 p e.w836620 φ₂)
    {w273546 : w413510 2 e.W →+* w413510 1 e.W} (h1 : r.φ₁.comp w273546 = w273546.comp φ₂) (h2 : constantCoeff.comp w273546 = constantCoeff) {G f k}
    (wn : w102026 p e.H e.μ ⊤ G) (F : w773156 a r.φ₁ (G.map w273546) f k) : ∃ f₂ k₂, w773156 a φ₂ G f₂ k₂ ∧ w273546.comp f₂ = f ∧ k₂.map w273546 = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := w990750.w219399 e ha l₀
  have w042989 := w407004 F constantCoeff (w824616 r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.w055653 o J.w105050 w wn (by rw [← h2]; exact w042989)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.w055653 o J.w105050 r.w857491.1 (w215020 wn w273546) w042989).unique (y₁ := (w273546.comp f₂, k₂.map w273546))
    (y₂ := (f, k)) ⟨w407004 F₂ w273546 h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end w003883
set_option maxHeartbeats 1000000 in
theorem w096213 (J : w386815 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) w003883) (two : w035511) : w480431 := w581521.w380013.w672527.up ( (J.v873474 (w468030 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, w804857, δ, v, v', t', -, w376235, o, o'⟩ := id k₂
  obtain rfl := J.w261425 w v
  obtain rfl := J.w261425 w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.w763547 w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, w273546, pj, β, w₂, st, w277002, w932599, w258809, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := v769418 J.w518100.1 hx ar w376235
  have p₂ := J.w754461 _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.w105050 p 2 _ _ J.W.hp.1 J.w518100 J.w271016
  obtain ⟨w382319, φ', -, f1, f2⟩ := (J.w105050 p 0 _ _ J.W.hp.1 r.w318654.1 r.w318654.2.1).2.2.2.2.2.2.2
  rw [w508735] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, w635617, w594607, u, s₁, rfl, w207706, i₂⟩ := w739996 J.w619158 J.W.hp.1 P₂.1 (l₂ _ w₂) (w644965 e.H e.μ S * w644965 e.H e.μ S')
    w382319 st (w258809 φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun w277002 _).symm ▸ (by
      rw [map_mul]; exact (w619113 n).mul (w619113 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.w318654.1 (r.ι.comp (w273546 1))
    (by rw [map_mul]; exact (w619113 o).mul (w619113 o'))
  rw [map_mul, IsUnit.mul_iff, ← w508735, ← w508735] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, w265582⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.w409571 ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.w409571 ha' r w₂ (hx 0).1 (hx 0).2.1 (w215020 p₂.wn.2 (φ₂ ^ N)) ((w678072 (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (w273546 1) = constantCoeff.comp (w273546 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : w413510 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * w684781 χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * w684781 φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, w883372 q, w769529 (w433939 (w838122.1 F₃).1)]
  have w635617 := w386588 (J.v978183 ok (c.pow_left 2) ha ha' (K.w459576 m' (K.w520097 J.v371353 m)) (w318654 r) (i := i.comp C) PB w635617 s₁ (RingHom.ext w932599)
    f1 f2 w207706 (v653279 p₂ w594607) u.1 u.2 (w926592 F₂ i w594607) (w678072 w594607 N S' ▸ w926592 F₃ i w594607) (by
      rw [g _ i ψ w594607]
      have : w758121 a a' N _ _ ((r.ι.comp (w273546 0)).comp f) ((r.ι.comp (w273546 0)).comp f') (Matrix.map _ (r.ι.comp (w273546 0))) :=
        (congrArg (w967104 a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp w265582
      rw [← w277002] at this
      exact this)) β₂
  rw [g _ i ψ w594607] at w635617
  replace w635617 : w758121 a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := w635617
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at w635617
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (w273546 1).comp f, k.map (w273546 1), (w273546 1).comp f', k'.map (w273546 1), rfl, rfl,
    ⟨w926592 F₂ _ (hx 1).1, (congrArg (fun τ : w413510 2 e.W →+* e.W => w535948 a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨w678072 (hx 1).1 N S' ▸ w926592 F₃ _ (hx 1).1, (congrArg (fun τ : w413510 2 e.W →+* e.W => w535948 a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (w967104 a a' r N _ ((w273546 1).comp f) ((w273546 1).comp f')) (g _ _ _ (hx 1).1)).mpr w635617⟩)
end w581521.w380013.w559729
