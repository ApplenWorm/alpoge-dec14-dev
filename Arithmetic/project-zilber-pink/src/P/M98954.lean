import P.M12834
import P.M13236
import P.M23170

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
section
variable {n l m : ℕ} {H : w692049.w555103 n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem w303071 {Λ : w476069.v574918 l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : w427199 n A} (h : g ∈ w476069.G H Λ ⊤) : g.map φ ∈ w476069.G H Λ ⊤ :=
  (sup_le (w476069.w935568 fun ν u _ _ => Submonoid.mem_comap.2 ((w476069.w956639 φ ν u).symm ▸ w476069.w202949 (w476069.w553200 ν trivial trivial)))
    (w476069.w185369 fun i a b x _ => Submonoid.mem_comap.2 ((w476069.w124579 φ h2 i x).symm ▸ w476069.w808477 a b trivial)) :
      w476069.G H Λ ⊤ ≤ (w476069.G H Λ ⊤).comap φ.mapMatrix) h
theorem w378780 {a : w151962 n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : w568236 H a (Ideal.span {π}) x x' Y) :
    w568236 H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q P' Q' : w300491 e} {y y' : w295602 D.n ℝ}
  {a u η : w427199 D.n (w119390 p)} {c : w289150 e.w C e.s 3} {h : w427199 e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def w290879 : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : w427199 e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ w234091 D p ∧ c.w662836 x y E ∧ w138400 C y y' u τ ∧
  c.w662836 (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem w343873 (s : w773707 τ P P') (t : Eq P' Q') : w773707 τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, w400288 v t, w, y', k, k', E, m, l, v475396 r t⟩
theorem w353656 {x} (u : w588642 P c x h) (g) : w588642 (P.v099498 g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := w506488 u; w373776 u.1 (by rw [Matrix.mul_assoc]; exact w911472 w g) k o
theorem w984541 (s : w773707 τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : w773707 τ (P.v099498 g) (P'.v099498 (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, w353656 u g, ?_, w, y', k, k', _, m, l, w911472 r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact w353656 v _
variable (h3 : 3 < p) (fn : w365847) (G : w161820 e τ τ')
include h3 fn G
theorem w094178 (s : w773707 τ P P') (t : w957932 P.y P.a y a) (m : w138400 C y y' u τ) : w957932 P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (w623584 r).symm.trans (w330447 h3 fn t (G.w845128 h3 k l) m)
theorem w353764 (s : w290879 P P' τ τ') (s' : w290879 Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, w206125, u₁, E₁', h₁, w₁, -, o₁, r₁, w443317, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = v159054 α y), (rfl : a₁ = w342685 p α * a), f⟩ := v475396 (w237871 w) (v475396 t w₁)
  obtain ⟨k, -, -, j⟩ := w317807 h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    w458016 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := w820982 h3 fn hk r r₁
  refine v475396 (w237871 v) (v475396 ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' w443317 j, Matrix.map_mul, Matrix.mul_assoc]
theorem w177767 (s : w773707 τ P P') : w290879 P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := w506488 u
  obtain ⟨z, b, F, t', k', o'⟩ := w506488 v
  obtain ⟨y', j, r⟩ := G.ex (w073508 (w238020 o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((w094178 h3 fn G s (w623584 t) r).symm.trans (w623584 t')).w499190 h3 (w459576 r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, w570223 g o', v475396 (w782293 g rfl rfl (Matrix.mul_assoc _ _ _)) (w237871 t')⟩
theorem w648601 {x} (u : w588642 P c x h) : ∃ P', w773707 τ P P' ∧ w588642 P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := w506488 u
  obtain ⟨y', j, r⟩ := G.ex (w073508 (w238020 o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (w073508 u.2.1.1)
  obtain ⟨F, s⟩ := w463005 (P := ⟨y', j * a, h.map τ * E'⟩) (w330447 h3 fn (w623584 t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := w373776 (h := h.map τ) u.1 w307845 (w459576 r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem w637359 (s : w773707 τ P P') (s' : w773707 τ Q Q') (t : Eq P Q) : Eq P' Q' := w353764 h3 fn G (w177767 h3 fn G s) (w177767 h3 fn G s') t
theorem w316304 {x} (s : w773707 τ P P') (u : w588642 P c x h) : w588642 P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := w648601 h3 fn G u; w400288 v (w637359 h3 fn G r s w307845)
theorem w231661 (n : v896959 D p) (s : w773707 τ P P') (g : η ∈ w234091 D p) : w773707 τ (P.v475459 η) (P'.v475459 η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := w177767 h3 fn G s
  obtain ⟨_, _, _, t⟩ := w922289 h3 n m (w344974 w η) (w893178 k g) o
  obtain ⟨_, s', -⟩ := w648601 h3 fn G t
  exact w343873 s' (w353764 h3 fn G (w177767 h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, w344974 w η, w893178 k g, o, r, o',
    by rw [← mul_assoc]; exact w344974 v η⟩ w307845)
theorem w938022 (s : w773707 τ P P') (s' : w773707 τ Q Q') (t : v035323 P Q) : v035323 P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (w073508 (w474683 w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (w073508 (w474683 w' u'.2.1).1)
  refine w583579 (w094178 h3 fn G s (w623584 w) r) (w094178 h3 fn G s' (w623584 w') r') (w459576 r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.v957874 h3 m c r' (w073508 (w201943 sp))
  have w798844 := w459576 (w558873 h3 (w859955 g)) k
  obtain ⟨γ', g', rfl, f⟩ := (w330447 h3 fn ⟨1, _, Nat.coprime_one_left p, w316940 g, (w149260 _ _).symm, rfl⟩ r r₁).w499190 h3 (w459576 r.1 k)
    (w459576 r₁.1 w798844)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ w917721 (w003214 (fun _ => w367226 w798844) q) (w769196 (fun _ => w367226 r'.1) cg)⟩
theorem w075137 (s : w773707 τ P P') (s' : w773707 τ Q Q') (t : w625294 P Q) : w625294 P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨w938022 h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, w316304 h3 fn G s' v, by rwa [G.co, G.nu], w378780 τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact w316304 h3 fn G s u
theorem w072737 (G' : w161820 e τ₂ τ₂') (s : w773707 τ P P') (s' : w773707 τ₂ P' Q') : w773707 (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.w845128 h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := w463005 (w094178 h3 fn G' s' (w623584 r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, w316304 h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem w296984 (s : w773707 τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : w704268 P h b) :
    w704268 P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.w285451 _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.w285451 _).1 a.2))
  have t' := w378780 χ t
  rw [map_natCast, show χ.comp (e.w836620.comp x) = e.w836620.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨w303071 two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact w316304 h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem w165869 (grp : w993993) (fn : w365847) : w874511 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, w792351, w172155, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := w995517 h3 fn w172155
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (w648601 h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨w637359 h3 fn G s s', w938022 h3 fn G s s', w075137 h3 fn G s s'⟩, fun η g => w231661 h3 fn G (w283741 w792351) s (G2 g),
    w984541 s _ (co f), fun P'' s' => by rw [pow_succ']; exact w072737 h3 fn G G' s s', fun h b => w296984 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem w822040 (grp : w993993) (fn : w365847) : w604465 := fun D C g w996693 =>
  let ⟨c, _, grp⟩ := grp D C g w996693
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (w995517 (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.w488808⟩

end w581521.w380013.A
