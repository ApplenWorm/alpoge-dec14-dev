import P.M00576
import P.M30939
import P.M23170

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix w559729 w990750 MvPowerSeries
open w692049 (w555103)
variable {n l m m' p N : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : w151962 n m R} {a' : w151962 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : w427199 n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem w785948 (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ w476069.G H Λ S) :
    g.map τ ∈ w476069.G H Λ' S' :=
  (sup_le (w476069.w935568 fun ν u a b => Submonoid.mem_comap.2 ((w476069.w956639 τ ν u).symm ▸ w476069.w202949 (w476069.w553200 ν (hA _ a) (hA _ b))))
    (w476069.w185369 fun i a b x c => Submonoid.mem_comap.2 ((w476069.w124579 τ h2 i x).symm ▸ w476069.w808477 a (le b) (hA _ c))) :
    w476069.T H S ⊔ w476069.U H S Λ ≤ (w476069.G H Λ' S').comap (τ.mapMatrix : w427199 n A →+* w427199 n B)) h
theorem w888890 (h : g ∈ w476069.G H Λ S) : w467740 H Λ g := by
  have one : w467740 H Λ (1 : w427199 n A) := w752984 Λ.zero_mem _
  let M : Submonoid (w427199 n A) := ⟨⟨{g | w467740 H Λ g}, fun a b => w467740.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (w476069.w935568 fun ν u _ _ => w752984 Λ.zero_mem _) (w476069.w185369 fun i _ b x _ => ?_) : _ ≤ M) h
  have s : w467740 H Λ (ad H.L A (Pi.single i 1)) := w734571.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (w467740.smul (M.pow_mem s 2) _)
theorem w993321 (h : w231902 H Λ g) : w231902 H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem w071384 (h : w102026 p H μ Λ G) : w102026 p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, w993321 a, b⟩
theorem w689350 (h : w938593 p H Λ N Γ) : w938593 p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem v754230 (h : w231902 H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (w433939 h)
theorem v599770 (h : w231902 H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (w433939 h)
theorem v817012 (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : w427199 n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem w796729 (h : w697109 φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : w697109 ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [w697109, v817012 τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem w215020 (h : w102026 p H μ Λ G) (τ : A →+* B) : w102026 p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, w179757 a τ, by rw [b, Matrix.map_mul, w449680]⟩
theorem w104684 (τ : A →+* B) (c : A) (g : w427199 n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem v881710 (τ : A →+* B) : (1 : w427199 n A).map τ = 1 := map_one τ.mapMatrix
theorem w049925 (h : w938593 p H Λ N Γ) (τ : A →+* B) : w938593 p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using w030529 τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, w104684, v881710, map_pow, map_natCast]⟩,
    w467740.map (H := H) (S := Λ) h.2.2 τ⟩
theorem w499337 (r : IsRegular (p : A)) (h : w938593 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem w501676 (h : w664428 p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : w664428 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact w378780 τ t (w084451 τ), Matrix.map_mul⟩
theorem w437574 (h : w889322 p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : w889322 p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨w179757 a τ, w384863 b τ, _, w501676 c τ e, w796729 d τ e⟩
theorem w664998 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem w883372 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (w684781 φ G Γ N).map τ = w684781 ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (w072818 φ G N).map τ = w072818 ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact v881710 τ
    | succ N ih => rw [w072818, w072818, Matrix.map_mul, ← ih, v817012 τ e]
  rw [w684781, w684781, Matrix.map_mul, this, v817012 τ (w664998 e N)]
theorem w445489 {J : Ideal B} (τ : A →+* B) (h : v974137 (Ideal.span {π}) x x') (e : τ π ∈ J) : v974137 J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem v337716 (w603763 : w300258) (hp : p.Prime) {ψ : w413510 m A →+* w413510 m A} (w : w090729 p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((w603763 p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem v015092 (w603763 : w300258) (hp : p.Prime) {ψ : w413510 m A →+* w413510 m A} (w : w090729 p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (w603763 p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem w305471 (w603763 : w300258) (hp : p.Prime) (P : w590302 p A) (l : Lift p φ) {J : Ideal B} {u v : w413510 m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (w573381 : ∀ i, v (X i) ∈ J) : v974137 J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((w603763 p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (w573381 i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (w384715 : Lift p σ) (s : Function.Surjective σ)
include w384715 s
theorem w323419 (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (w384715 u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem w244202 (P : w590302 p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := v750018 P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := w323419 w384715 s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem w891602 (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : v974137 (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := w323419 w384715 s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : w613442 p H μ Λ) (o : a.v364617 p H μ Λ)
include K o
theorem v584265 (d : w544874 p I π) (m : v974137 (Ideal.span {π}) x x') (m' : v974137 (Ideal.span {π}) x x'') (t : w568236 H a I x x' Y)
    (t' : w568236 H a I x x'' Y') (f : w925180 H μ (Y * Γ)) (f' : w925180 H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := w141780 (w988352 m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.w199536 o d m₃ z (w304167 f (det_mul Y Γ ▸ (w433939 (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem w057840 (d : w544874 p I π) (x : R →+* A) {Z} (u : w231902 H Λ k) (f : w925180 H μ k) (z : w135607 H μ Λ Z) (h : w925180 H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, v974137 (Ideal.span {π}) x x' ∧ w568236 H a I x x' Y ∧ w925180 H μ (Y * k⁻¹ * Γ) := by
  have E := K.w113447 A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, w135607 H μ Λ Z → w231902 H Λ (ex H (π • Z)) := fun z => E.w107602 fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.w656176 _ _ a o A I π x d
  obtain ⟨Z₁, ⟨w617143, f1⟩, -⟩ := g2 _ (w939312 (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.w477719, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : w295602 n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.w611040], Matrix.one_mul]
    exact w384863 f _ : w925180 H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ w617143
  refine ⟨x', Y, m, t, ?_⟩
  have := w318516 (w318516 f2 (v165967 f1 (w433939 (w939312 (w939312 (lo z) u) (lo w617143))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, v754230 (lo w617143), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), v599770 (lo z), Matrix.mul_one] at this
variable (K' : w613442 p H μ Λ') (o' : a'.v364617 p H μ Λ') {η : R' →+* R} {k₀ : w427199 n R} (u : w231902 H Λ' k₀)
  (fl : ∀ i, w373940 H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : w544874 p I π) (m : v974137 (Ideal.span {π}) x x') (t : w568236 H a I x x' Y) :
    w568236 H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← w769529 (w433939 u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, v599770 u,
    v881710, Matrix.mul_one]
theorem w278907 {G₀} (f : w925180 H μ k₀) (b : w664428 p H a' a.φ η G₀) (c : w697109 a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : w590302 p A) (l : Lift p φ)
    (h : w889322 p H μ Λ a φ G x k) : w889322 p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := w612098 K.hp.1 K.hp.2 P
  have s₀ := w378780 x t₀ (w084451 x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨w939312 ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (w179757 u x), w318516 h2 (w384863 f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [w697109, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 u _)), e]

end w581521.w380013.Y
