import P.M05687
import P.M23441

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : w427199 n A}
theorem w678072 (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : w427199 n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← w374736, ← w374736, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem w883372 (e : ψ.comp τ = τ.comp φ) : (w684781 φ G Γ N).map τ = w684781 ψ (G.map τ) (Γ.map τ) N := by
  rw [w684781, w684781, Matrix.map_mul, w678072 e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [w522480, w522480, Matrix.map_mul, w678072 e, ih]
theorem v653279 (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨w215020 a.wn.1 τ, w215020 a.wn.2 τ⟩, w049925 a.up τ, w796729 a.w067924 τ e⟩
theorem w857009 (a : w697109 φ G₁ G c) : w684781 φ G₁ (Γ * c) N = w684781 φ G Γ N * c := by
  rw [w684781, w684781, Matrix.map_mul, mul_assoc, mul_assoc, w755115 a]
theorem w240083 (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : w351772 p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem w739996 (cp : w942839) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : w590302 p B) (s : v795985 p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : w590302 p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), w590302 p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ v795985 p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, w911673⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := w911673 B τ P.2 u
  obtain ⟨β', h7, -⟩ := w911673 R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (w911673 B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem v769418 (r : IsRegular (p : A)) {φ₁ : w413510 1 A →+* w413510 1 A} {φ₂ : w413510 2 A →+* w413510 2 A} {w273546 : Fin 2 → w413510 2 A →+* w413510 1 A}
    {pr : Fin 2 → w413510 1 A →+* w413510 2 A} (h : ∀ i, φ₁.comp (w273546 i) = (w273546 i).comp φ₂ ∧ constantCoeff.comp (w273546 i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (w273546 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ w842627 V₁ : w427199 n (w413510 1 A)} (a : w676963 p H μ Λ φ₁ G G' Γ U U' V) (b : w676963 p H μ Λ φ₁ G G' Γ U₁ w842627 V₁) :
    ∃ S S' T, w676963 p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (w273546 0) = U ∧ S'.map (w273546 0) = U' ∧ T.map (w273546 0) = V) ∧
      S.map (w273546 1) = U₁ ∧ S'.map (w273546 1) = w842627 ∧ T.map (w273546 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, w747348, w583709, rfl, w462446, rfl⟩ := b
  obtain rfl := w771491 r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have w919333 : ∀ i (M : w427199 n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : w427199 n (w413510 1 A)), (M.map (pr j)).map (w273546 i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : w413510 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have w046811 : ∀ i (M : w427199 n A), (M.map C).map (w273546 i) = M.map C := fun i M => by rw [← w919333 i M, ap, ite_eq_left rfl]
  have k : ∀ u v : w427199 n (w413510 1 A), w231902 H Λ u ∧ u.map constantCoeff = 1 → w231902 H Λ v ∧ v.map constantCoeff = 1 →
      (w231902 H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (w273546 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (w273546 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (w273546 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨w939312 (w179757 a.1 _) (w179757 b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : w427199 n (w413510 1 A)) (z : w427199 n (w413510 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨w915672, d3, w207706⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨w905775, w485701, w816711⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (w919333 · Γ) a1 w747348
  have e2 := q _ _ _ _ _ (Γ.map C * w237790 p H μ _) (fun i => by rw [Matrix.map_mul, w919333, w449680]) a2 w583709
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (w273546 i) = (y.map (w273546 i)).map φ₁ := fun i => (congrArg (fun f : w413510 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, w915672, w905775], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (w433939 w905775.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, w449680, w769529 (w433939 w905775.1), w769529 (w433939 (w179757 w915672.1 φ₂)), t, w046811, d1, d2, d3, w485701, f1, f2, w207706, w816711, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (w433939 a.2.2.2.1)], by rw [← w462446, mul_nonsing_inv_cancel_right _ _ (w433939 b.2.2.2.1)]⟩
end

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N : ℕ} {κ : w427199 D.n (w119390 p)} {A B : Type} [CommRing A] [CommRing B]
theorem w386588 {a a' : w933418.w289150 e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : w758121 a a' N κ j x x' Γ) (τ : A →+* B) :
    w758121 a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, w358485 t τ (w487574 τ), by rw [← Matrix.map_mul]; exact w746789 τ s⟩
variable (e) in
structure w965268 : Prop extends w484388 e where
  W : w403676 p e.H e.μ ⊤
  w619158 : w942839
  w902978 : w943955 (rfl : w925875 = w820043 _) e
  w470041 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : w427199 _ B), w590302 p B → Lift p φ → w351772 p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (w644965 e.H e.μ G) → IsUnit (w644965 e.H e.μ G') → ∃ Z, w135607 e.H e.μ ⊤ Z ∧ w925180 e.H e.μ (ex e.H ((p : B) • Z) * w684781 φ G Γ N)
  w754461 : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : w413510 m e.W →+* w413510 m e.W) G₁ w315772 Γ, w090729 p φ ψ →
    w676963 p e.H e.μ ⊤ ψ G G' γ G₁ w315772 Γ → Pair p e.H e.μ ⊤ ψ N G₁ w315772 Γ
theorem w766485 (k : w820043 w484388) (W : w552677) (w603763 : w300258) (cp : w942839) : w820043 w965268 := (k.v873474 (W.v873474 (w820043.v873474 (w902978 W w603763) ((w358629 v121985).v873474 (w358629 (w348426 w603763)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.w518100 a).2.2 m ψ _ _ _ w b).1⟩
namespace w965268
variable (J : w965268 e)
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
end w965268

set_option maxHeartbeats 1000000 in
theorem w430035 (J : w820043 w965268) (two : w616915) : w230509 := (J.v873474 (w634623 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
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
    (congrArg (w967104 a a' r N _ ((w273546 1).comp f) ((w273546 1).comp f')) (g _ _ _ (hx 1).1)).mpr w635617⟩

end w581521.w380013.w559729
