import P.M26327
import P.M31161

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A MvPowerSeries
open w559729 (w179757 w860305 w433939 w939312 w835229 w384863 w769529 w449680)
open w990750 (w613442 w378780 w803677 w084451 w612098 w219399 w305302)
open w933418 (w940399 v159054 v083616 w289150)
variable {D : w063846} {𝒞 : D.v410370} {p M N L L' : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {y y' z z' : w295602 D.n ℝ} {α β : w427199 D.n ℚ}
  {u u' v v' κ : w427199 D.n (w119390 p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : w289150 e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem w233964 (h3 : 3 < p) (l : 3 ∣ L) {c : w289150 e.w 𝒞 e.s L'} {η g x E} (o : w933418.Over a c η g 1) (h : a.w662836 x y E) :
    c.w662836 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, w501138, Matrix.mul_one, ← w823089 h3 l h h1] at q
  rwa [w221738, q] at h2
theorem w007366 : e.w.w612089 e.v.σ := fun x m => e.toLoc.v269580.2 ((e.v.fr x).2 ((e.w285451 x).1 m))
variable (τ' ι u) in
structure w534253 : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', w138400 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', w933418.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.w662836 x y E → w138400 𝒞 y y' v e.v.σ → w929197 L v u → ∃ E', b.w662836 ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.w662836 z y E ∧ c.w662836 (τ'.comp z) y' E'
theorem w025914 (g : w427199 e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem w246279 (b h : w427199 e.s.N e.K) : (e.w539019 b N h).map e.σ = e.w539019 (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.w539019, Loc.w539019, Matrix.map_mul, ih]
theorem w620125 {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : w427199 e.s.N e.K} (h : g ∈ w476069.G e.H Λ S) : g.map e.σ ∈ w476069.G e.H Λ S :=
  w785948 two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.w836620 ⟨a, h⟩).2]) le_rfl h
theorem w452833 {Λ b h G} (w : e.w696482 Λ b h G) : e.w696482 Λ (b.map e.σ) (h.map e.σ) (G.map e.w836620) := ⟨w620125 (.inl rfl) w.1, w215020 w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, w104684, map_natCast] at this
  exact this⟩
theorem w015458 {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : w380013.v667774 e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem w296213 (w603763 : w300258) (bij : Function.Bijective e.w836620) {r : w682062 e.toLoc} {Λ b h h' G G' Γ} (o : w051209 e.toLoc r Λ N b h h' G G' Γ) :
    w051209 e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.w836620)) (G'.map (MvPowerSeries.map e.w836620))
      (Γ.map (MvPowerSeries.map e.w836620)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, w560602, w531508, w142267, a7⟩, n, n'⟩ := o
  have c := v015092 w603763 v387606 r.w857491.1
  generalize hs : MvPowerSeries.map e.w836620 = s at c ⊢
  have w922812 : ∀ g : w427199 e.s.N e.W, (g.map e.w836620).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.w836620 (g i j)).symm
  have hh : ∀ {G : w427199 e.s.N (w413510 1 e.W)}, (p : w413510 1 e.W) ∣ w644965 e.H e.μ (G.map s) → (p : w413510 1 e.W) ∣ w644965 e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show w644965 e.H e.μ (G.map s) = s (w644965 e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.w836620 f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), w231902 e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨w179757 (a2 k m).1 s, by rw [← v881710 e.w836620, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.w836620, w452833 w, w452833 w', ?_, ⟨⟨w215020 pr.wn.1 _, w215020 pr.wn.2 _⟩, w049925 pr.up _, w796729 pr.w067924 _ rfl⟩,
    ⟨g₀.map e.w836620, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, w449680], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, w104684, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [w922812, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [w922812, ← w449680 s, ← Matrix.map_mul, ← Matrix.map_mul, w560602, Matrix.map_mul (L := _ * _)]
  · rw [w531508, w922812, v817012 s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, w449680, w769529 (w433939 (w179757 (a2 β (by simp)).1 _))]
  · rw [w922812, ← Matrix.map_mul, w142267, Matrix.map_mul]
  · rw [w922812, a7, Matrix.map_mul]
section
variable (K : w613442 p e.H e.μ ⊤) (T : w534253 u τ' ι)
include T
theorem w534253.v687841 (φ φ' i) : w373940 e.H (e.v157470 a φ) (e.v157470 b φ') (a.d i) (.id _) ι.toRingHom (1 : w427199 _ _)⁻¹ := by
  rw [w373940, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : w427199 _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem w534253.v685860 (P : w590302 p A) {x x' Y} (h : w964814 a (Ideal.span {(p : A)}) x x' Y) :
    w964814 b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := w305302 e T.m.1
  obtain ⟨φ', l'⟩ := w305302 e T.m.2
  have := pull K (w219399 e T.m.1 l) K (w219399 e T.m.2 l') w835229 (T.v687841 φ φ') (w612098 K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [v881710, v881710, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact w803677 this _ _
theorem w534253.w002935 (P : w590302 p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : w773156 a φ G x k) : w773156 b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : w933418.Lift b φ' := fun f => by
    have := w084451 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := w219399 e T.m.1 l₀
  have := w278907 K o K (w219399 e T.m.2 l') w835229 (T.v687841 φ₀ φ') w990750.w906533 ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.v122109 (w219399 e T.m.2 l') (w612098 K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [v881710, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [v881710, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : w161820 e e.v.σ τ')
include G
theorem w243223 : τ'.comp e.ι = e.ι.comp e.w836620 := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem w137984 (w603763 : w300258) (K : w613442 p e.H e.μ ⊤) (T : w534253 u τ' ι) {r : w682062 e.toLoc} {P : w300491 e} {h F f k} (m : w138400 𝒞 P.y y' u e.v.σ)
    (w117922 : P.a ∈ w784683 D p 3) (t : w854281 a r P h F f k) : ∃ Q : w300491 e, Q.a = u * P.a ∧ w773707 e.v.σ P Q ∧ w854281 b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.w836620)) (((MvPowerSeries.map e.w836620).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.w836620)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, w871141, z, w802905, w538570⟩ := T.on _ _ _ _ _ o m w608540
  obtain ⟨w450018, w, m, l⟩ := m
  have z := w603763 p 1 _ _ v387606 r.w857491.1.1 r.w857491.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, w373776 (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) w871141
    (by rw [← q]; exact w307845) w117922 w802905, w373776 w871141 w307845 (w459576 w450018 w117922) w538570, fun f => G.co _,
    y', w, u, _, m, l, w307845⟩, T.w002935 K z.2.2.1 (z.2.1 _ r.w857491.1) ⟨φ₀, l₀, w437574 t _ (v015092 w603763 v387606 r.w857491.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, w243223 G] at o'
  · rw [w025914, Matrix.map_mul]; rfl
include h3
theorem w389970 (c : M.Coprime p) {a : w289150 e.w 𝒞 e.s (3 * M)} (w845128 : a ∈ e.𝒜 _) (m : w138400 𝒞 y y' u e.v.σ) :
    ∃ (b : w289150 e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), w534253 u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, w841755, ι, ⟨c₀, w871141, j, s, s'⟩, t⟩ := e.w369873.w620617 _ τ' _ _ _ w (.inl w007366) G.co h a w845128
  have c' := (w915672 h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨w845128, w841755⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.w369873.iso _ a w845128 b w841755 c₀ w871141 ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (w151568 m' c' (w917721 (l' _ m' c') (w917721 q (w125699 (l _ m' c')))))
  have w802905 := w233964 h3 (Dvd.intro M rfl) s'.2 o
  have w538570 := w233964 h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, v881710, v881710, Matrix.one_mul] at w802905 w538570
  exact ⟨E', o', c₀, w871141, _, w802905, w538570⟩
variable (fn : w365847) (w482155 : w700457) (c : M.Coprime p) {a a' b b' : w289150 e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : w534253 u τ' ι) (T' : w534253 u' τ' ι') (w655860 : κ ∈ w784683 D p 3)
include fn w482155
theorem w650273 (o : w038703 e N α y) (m : w138400 𝒞 y z v e.v.σ) (m' : w138400 𝒞 (v159054 α y) z' v' e.v.σ) (q : w342685 p β * v = v' * w342685 p α) :
    w038703 e N β z := by
  obtain ⟨d, β₀, w529665, θ, h, c, k, k', rfl, t, w249717, s, s', q'⟩ := o
  obtain ⟨w, w383109⟩ := (e.w883369.fix _ (.inl w007366)).2
  obtain ⟨W, w535527, l⟩ := G.w488808 _ _ _ w383109
  have w487940 : w138400 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨w535527, w, w383109, l⟩
  have f := (w110703 t).mul ((w110703 e.w883369.w698839).pow N)
  rw [← w354353, q', w354353, w578470 e.w641148.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := w820982 h3 fn k w487940 m
  obtain ⟨β₁', k₁', -, q₁'⟩ := w820982 h3 fn k' w487940 m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, w249717, s, s', w897329 (w632848 h3 w535527.1 ?_)⟩
  rw [w439922, w439922 β₁', mul_assoc, mul_assoc, q₁, ← w559180 h3 w482155 e.tow837581 w487940 f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← w439922, ← w439922, q']
include c T T' w655860
theorem w007574 {ξ w005195 Γ} (o : w038703 e N α y) (t : w279396 e N a a' κ α y ξ w005195 Γ) : ∃ β z, w038703 e N β z ∧
    w279396 e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp w005195).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.v957874 h3 m0 c m₀ (w073508 (w238020 s))
  obtain ⟨z', v', m', g2⟩ := G.v957874 h3 m0 c m₀' (w073508 (w238020 s'))
  obtain ⟨β, w383048, rfl, w⟩ := w820982 h3 fn k m m'
  obtain ⟨E₁, w802905, c₁, w871141, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, w538570, c₂, mc', ζ', w080042, w773159⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (v387606 (p := p)).ne_zero)
  refine ⟨β, z, w650273 h3 G fn w482155 o m m' w, w383048, ?_, E₁, E₂, w802905, w538570, ?_⟩
  · have i := w396064.1 m.1.2.2
    have := w003214 (w396064.1 m₀.1.2.2) (w769196 i (w125699 g1))
    rw [mul_assoc, w282462 h3 m₀.1.1, w994853 h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (w342685 p β), ← w282462 h3 m.1.1, ← mul_assoc, w]
    exact w917721 (w003214 i (w917721 (w769196 (fun _ => w367226 m'.1) g) (w003214 (fun _ => w367226 w655860) g2)))
      (w769196 (fun _ => w367226 (w459576 m₀'.1 w655860)) this)
  rw [G.sg c₁ w871141 c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 w080042 m m' w r2 w773159
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem w128240 (bij : Function.Bijective e.w836620) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.w836620) {x x' Γ}
    (h : w760293 e N a a' κ j x x' Γ) :
    w760293 e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.w836620.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← w015458 (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ w005195 Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := w007574 h3 G fn w482155 c T T' w655860 o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← w015458 (σ := σ) (by rw [w243223 G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.w285451 _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.w285451 _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn w482155 c T T' w655860
theorem w019956 (fn : w365847) (w482155 : w700457) (w644784 : w460388) (w603763 : w300258) (ty : w090124) (nat : w670887) (w656176 : w366161) (grp : w993993) (w165869 : w874511) :
    w953919 := fun D 𝒞 g w996693 => by
  obtain ⟨c1, -, K⟩ := w990750.v457408 ty nat w656176 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g w996693
  obtain ⟨w915672, -, w165869⟩ := w165869 D 𝒞 g w996693
  refine ⟨c1 + c2 + w915672 + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, w456038, w475049, w303567⟩, ⟨k', w824431, w353047, w629055⟩, st⟩ w593578 w430135 => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace w165869 := fun P => (w165869 p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ v387606 (by omega) (w990750.w569586 e.tow681938)
  have h3 := K.hp.2
  simp only [pow_one] at w165869
  obtain ⟨τ', G⟩ := (w995517 h3 fn grp).1
  have bij := (w644784.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, w296213 w603763 bij 𝔞.ok⟩, rfl, rfl, ⟨_, w620125 (.inr rfl) w456038, w384863 w475049 e.σ.toRingHom,
    ?_⟩, ⟨_, w620125 (.inr rfl) w824431, w384863 w353047 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (w165869 P P' w593578).2.2.2.2 _ _ w303567
    rwa [Matrix.map_mul] at this
  · have := (w165869 Q Q' w430135).2.2.2.2 _ _ w629055
    rwa [Matrix.map_mul, w246279] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, w845128, ma', w117922, w634411, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => w073508 (w238020 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => w073508 (w238020 o.1))
  obtain ⟨b, ι, T⟩ := w389970 h3 G (c.pow_left 2) w845128 m
  obtain ⟨b', ι', T'⟩ := w389970 h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, w630743, t1⟩ := w137984 G w603763 K T m w117922 t
  obtain ⟨Q₂, a2, w367541, t2⟩ := w137984 G w603763 K T' m' w634411 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := v015092 w603763 v387606 r.w857491.1
  rw [w246279, ← v817012 _ (w664998 q N)] at t2
  have ψ' := w128240 h3 G fn w482155 (c.pow_left 2) T T' (w459576 w634411 (w520097 h3 w117922)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.v685860 K r.w318654.1 fun φ => w378780 s (ty φ) (w084451 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, v817012 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.w836620), Matrix.map_mul (f := MvPowerSeries.map e.w836620),
    w769529 (w433939 z), w883372 q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((w165869 P P' w593578).1 _ _ w630743).1 e1, ((w165869 Q Q' w430135).1 _ _ w367541).1 e2, T.m.2, T'.m.2, a1 ▸ w459576 m.1 w117922,
    a2 ▸ w459576 m'.1 w634411, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end w581521.w380013.Y
