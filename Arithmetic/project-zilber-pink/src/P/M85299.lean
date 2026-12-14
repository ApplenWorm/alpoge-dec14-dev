import P.M40760
import P.M86607
import P.M29628
import P.M87752
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ w315772 Γ c c' s : w427199 n A}
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N : ℕ} {κ : w427199 D.n (w119390 p)} {A : Type} [CommRing A]
namespace w003883
open w581521.w380013.w559729.w965268
variable (J : w003883 e) {a a' : w933418.w289150 e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem w407547 (P : w590302 p A) {x x' x₂ Γ Y} (h : w758121 a a' N κ j x x' Γ) (t : w964814 a' (Ideal.span {(p : A)}) x' x₂ Y) :
    w758121 a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := w141780 (w988352 (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.w649965 ha' (J.v592540 P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.w869118 ha' (J.v592540 P) (u (.id _)).1 (J.w230370 ha' (J.v592540 P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem w754706 (ok : w473265 e) (c : L.Coprime p) (m : κ ∈ w784683 D p 3) {φ : A →+* A} (t : w043594 e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (w644965 e.H e.μ G)) (u' : IsUnit (w644965 e.H e.μ G')) (b : w394300 e a φ x G)
    (F' : w773156 a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : w964814 a (Ideal.span {(p : A)}) x x₂ Y)
    (h : w758121 a a' N κ j x x' (k'⁻¹ * w684781 φ G Γ N)) : w758121 a a' N κ j x₂ x' (k'⁻¹ * w684781 φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := w990750.w219399 e ha l₀
  obtain ⟨w223984, y2⟩ := J.w609755 ha (J.v592540 t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.w113447 t.1).w100519 t.1.1 (v511422 t.1) w223984 fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨w382319, φ', l', f1, f2⟩ := (J.w105050 p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : v795985 p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, w635617, w594607, -, s₁, w277002, w207706, w747348⟩ := w739996 J.w619158 J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (w382319.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 w382319 st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, w111988, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun w594607 _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun w277002 _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun w277002 Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun w747348 _).trans (by simp),
    (DFunLike.congr_fun w747348 _).trans (by simp)⟩
  have E := J.w113447 PB
  have w769371 := w744254 s₁ (w240083 t.2.2.2 J.W.hp.1.ne_zero)
  have w332852 := (w734571.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : w476069.v574918 _)}) z ι).smul s
  obtain ⟨K, w752815, w635076, w975244⟩ : ∃ K : w427199 _ B, w231902 e.H ⊤ K ∧ (∃ V, w231902 e.H ⊤ V ∧ w237790 p e.H e.μ B * V = K * w237790 p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.w107602 (w332852.smul p), ⟨_, E.w107602 w332852, E.w044714 w332852⟩,
    fun τ q => (E.w477719 τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := v653279 pr w111988
  have cm : w697109 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 w752815 ψ))).symm
  have wn : w102026 p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := w635076
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, w449680] at d
    exact ⟨_, w939312 (w860305 (w179757 v ψ)) (w939312 g1 w752815), (w179757 w752815 ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, w568198, q⟩, -⟩ := J.W.move o PB w635617 w769371 (w529939 b ι w111988) wn (w860305 w752815) (w665366 cm (w433939 w752815))
  have w087246 : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (w433939 w752815)]
  have w105579 : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 w087246)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, w964814 a (Ideal.span {(p : A)}) x x₃ Y₃ → w925180 e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * w684781 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * w684781 φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := w378780 w568198 τ (w487574 τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.w171833 o (J.v592540 t.1) (w433939 (w179757 w752815 τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← w105579]; exact w384863 (v165967 F.2.1 (w433939 F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [w857009 cm, ← w883372 w111988, ← w769529 (w433939 (w838122.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv w087246,
      Matrix.map_mul, w769529 (isUnit_det_of_left_inverse w087246)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.w649965 ha (J.v592540 t.1) (w233179 (x := x))
  obtain rfl : Y₀ = 1 := (J.w609755 ha (J.v592540 t.1) w233179 y₀).1.1.1.mul_eq_left.1
    (J.w869118 ha (J.v592540 t.1) w233179 (J.w230370 ha (J.v592540 t.1) w233179 y₀ w233179 y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, w080042⟩ := key _ c2 x 1 y₀ (by
    rw [w975244 _ c2, s0, zero_smul, smul_zero, w161820.w287139, mul_one]; exact w801746.2 (w752984 (v585129 e.μ).zero_mem _))
  obtain ⟨w773159, w126696, w884570⟩ := key _ c1 x₂ Y y (by rwa [w975244 _ c1, s1, one_smul])
  have := w386588 (J.v978183 (N := N) ok c ha ha' m t (i := ι.comp j) PB w635617 s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 w207706
    ⟨⟨wn, pB.wn.2⟩, w262505 pB.up (w275190 w752815), w040872 cm pB.w067924⟩ (E.w994966 PB w635617 w769371 wn pB.wn.1 cm (w433939 w752815) (w428092 u ι)) (w428092 u' ι) ⟨φ₀, l₀, F⟩
    (w678072 w111988 N G' ▸ w926592 F' ι w111988) (by rwa [r1, r2, w080042, inv_one, mul_one])) β₁
  rwa [w773159, w126696, w884570, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem w267680 (r : w682062 e.toLoc) {G U f k c} (F : w773156 a r.φ₁ G f k) (w : w102026 p e.H e.μ ⊤ U) (u : w231902 e.H ⊤ c) (h : w697109 r.φ₁ U G c) :
    ∃ f' k' Y, w773156 a r.φ₁ U f' k' ∧ w964814 a (Ideal.span {(p : w413510 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, w456038, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (w990750.w219399 e ha l₀) J.pS (J.w697152 r) (w744254 r.w318654.2.2.2 (w933956 r.w318654.2.2.1)) b w (w939312 (w860305 u) w456038)
    (w040872 q (w665366 h (w433939 u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, w102200 t, by rw [d, mul_nonsing_inv_cancel_left _ _ (w433939 u)]⟩
end w003883
set_option maxHeartbeats 1000000 in
theorem w607952 (J : w386815 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) w003883) (w042884 : w030203) (w803911 : w937169) : w627122 := w581521.w380013.w672527.up ( (J.v873474 (w386815.v873474 w042884 w803911)).mono fun {_ _ p _} e ⟨J, w042884, w803911⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, w974190⟩ P Q P' Q' h₂ _ w804857 ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ w951349 w770535 w548667 v' ⟨c', mc', e'⟩ w733864
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id w974190
  obtain ⟨U₀, v⟩ := J.w171003 w548667
  obtain ⟨c, rfl, ac⟩ : ∃ c : w427199 _ e.W, h₂ = h * c.map e.W.subtype ∧ w231902 e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := w548667
    obtain ⟨k₃, m₃, q⟩ := (((w042884.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 w951349).2
    obtain ⟨c, q', ac⟩ := (J.w327204 (mul_mem (mul_mem m₁ m₃) (J.w327204 m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.w763547 (w674759 m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.w327204 mc').2
  subst e'
  have c1 := J.w293848 w.1 w.2.2 v.2.2
  have c2 := J.w293848 w'.1 w'.2.2 v'.2.2
  have E := J.w113447 J.w518100
  obtain ⟨d, ad, hd⟩ := E.w988505 J.w518100.1 (v511422 J.w518100) ac (E.low J.w518100 J.w271016 (w933956 (J.w894606 ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.w857491.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.w836620 N U₀ w804857 (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, w175277 (w860305 ac') pr.up ac,
    w040872 c1 (w040872 pr.w067924 (w665366 c2 (w433939 ac')))⟩
  have p₁ := J.w754461 _ N _ _ _ pr 1 _ _ _ _ r.w857491.1 ar
  have p₂ := J.w754461 _ N _ _ _ p₀ 1 _ _ _ _ r.w857491.1 a₂
  have w736026 : ∀ G, ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ G → IsUnit (w644965 e.H e.μ (G.map r.ι)) := fun G n => by rw [w508735]; exact w619113 n
  have nz : ∀ S G c, w102026 p e.H e.μ ⊤ S → w102026 p e.H e.μ ⊤ G → w697109 r.φ₁ S G c → w231902 e.H ⊤ c → ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ G →
      ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ S := fun S G c a b q u n d => w678882.v885041 r ((J.w113447 r.w318654.1).w994966 r.w318654.1 r.w318654.2.1 (w933956 r.w318654.2.2.1)
    (w215020 a _) (w215020 b _) (w796729 q r.ι r.w857491.2.1) (w433939 (w179757 u _)) (w736026 G n)) (by rw [w508735]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, w804857, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (w433939 ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (w179757 ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (w179757 ac' _) n'⟩,
    rfl, rfl, rfl, w548667, w733864, fun M w335936 => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, w265582⟩ := s M w335936
  dsimp only at F O F' O' w265582
  have ne : ∀ P P' P₁ : w300491 e, w625294 P P' → Eq P P₁ → w625294 P₁ P' := fun P P' P₁ n q => (w042884.1 _ _ ((w042884.1 _ _ (w042884.1 _ _ n).1).2.1 _ (.inr q))).1
  have w466947 := w179757 (w179757 ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.w267680 ha r F p₂.wn.1 (w179757 ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.w267680 ha' r F' (w215020 p₂.wn.2 (r.φ₁ ^ N)) w466947
    (w796729 q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, w731638, w969539⟩ := w803911 M w335936 a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ w951349 e1) w548667 (w358485 y constantCoeff (w487574 _))
    (w179757 (w838122.1 F₂).1 _) (w384863 (w838122.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, w457809, w972280, w652394, w656007⟩ := w803911 M w335936 a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ w770535 e2) w733864 (w358485 y' constantCoeff (w487574 _))
    (w179757 (w838122.1 F₂').1 _) (w384863 (w838122.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, w738371, w678072 (w824616 r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, w457809, ha, ha', g2, w972280, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, w969539⟩, ⟨F₂', w656007⟩, ?_⟩
  show w967104 a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * w684781 r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' w265582 ha ha' p₁ q w736026 nz n n' m m' g2 w731638 w652394 ac' w335936
  obtain ⟨w456038, w475049, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := w838122.1 F
  have w₁ := J.w717462 ha J.pS (J.w697152 r) ⟨φ₀, l₀, b₁⟩
  have w959806 := (J.w609755 ha (J.v592540 J.pS) (y φ₀).1 y).1
  have w901109 := (J.w609755 ha' (J.v592540 J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, w262505 p₁.up (w275190 w456038), w040872 q₁ p₁.w067924⟩
  have F₃ := w926592 F' r.ι r.w857491.2.1
  rw [w678072 r.w857491.2.1] at F₃
  obtain ⟨z, Z, w317680, s⟩ := J.w407547 ha' r.w318654.1 (J.w754706 ha ha' ok (w335936.pow_left 2) (K.w459576 m' (K.w520097 J.v371353 m)) (w318654 r)
    (v653279 pp r.w857491.2.1) (w736026 _ (nz _ _ _ w₁ p₁.wn.1 q₁ w456038 n)) (w736026 _ n')
    ⟨φ₀, l₀, w529939 b₁ r.ι r.w857491.2.1⟩ F₃ (w358485 y r.ι (w487574 _)) (by
      rw [← w883372 r.w857491.2.1, w857009 q₁, ← w769529 (w433939 (w838122.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact w265582)) (w358485 y' r.ι (w487574 _))
  refine ⟨z, Z, w317680, w572866 (κ := Q₁.a * P₁.a⁻¹) (w206640.2 fun q => (w206640.1 w652394 q).w040872 ?_ (norm_nonneg _) (K.w367226 m') (K.w367226 (K.w520097 J.v371353 g2))) ?_⟩
  · have := ((K.w367226 (K.w520097 J.v371353 m)).mul (w206640.1 w731638 q).symm zero_le_one (norm_nonneg _)).mul (K.w367226 (K.w520097 J.v371353 g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.w282462 J.v371353 g2.1, K.w994853 J.v371353 m.1, mul_one, one_mul] at this
  rw [← w883372 r.w857491.2.1, w857009 q₁, ← w769529 (w433939 (w838122.1 F').1), ← w769529 (w433939 w959806), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [w857009 q]
  simp only [w684781, Matrix.map_mul, w769529 (w433939 (w179757 ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (w433939 w959806), mul_one,
    mul_nonsing_inv_cancel_left _ _ (w433939 w901109)])
end w581521.w380013.w559729
