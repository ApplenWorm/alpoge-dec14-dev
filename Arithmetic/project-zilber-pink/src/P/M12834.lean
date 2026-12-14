import P.M15574

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w692049 (w277309)
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
variable {D : w063846} {C : D.v410370} {p d n M : ℕ} {y y' y'' z z' : w295602 D.n ℝ} {α β : w427199 D.n ℚ} {a b u v : w427199 D.n (w119390 p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → w427199 D.n ℤ}
theorem w245270 {A B : w427199 n ℤ} : w217210 M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem w818611 {A B : w427199 n ℤ} (h : w217210 M A B) : w929197 M (w342685 p (w277309 A)) (w342685 p (w277309 B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (w342685 p (w277309 A) - w342685 p (w277309 B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [w342685, w277309], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem w502637 (h : w977758 w a) (h' : w977758 w' b) : w977758 (fun N => w N * w' N) (a * b) := fun M m c => by
  have := w917721 (w769196 (fun _ => w688415 (w M)) (h' M m c)) (w003214 (fun _ => h'.int) (h M m c))
  rwa [← w439922, ← show w277309 _ = _ * w933418.w277309 _ from w418333 _ _] at this
theorem w196770 (h : w977758 w a) (k : ∀ N, 0 < N → w217210 N (w' N) (w N)) : w977758 w' a := fun M m c => w917721 (w818611 (k M m)) (h M m c)
theorem w540772 (c : ℚ) (α : w427199 n ℚ) : w342685 p (c • α) = w626589 p c • w342685 p α := Matrix.ext fun i j => map_mul (w626589 p) c (α i j)
theorem w805287 (l : w502244 w w' α β) (m : C.w180751 τ y y' w) (h : ∃ A, w277309 A = (d : ℚ) • α) : ∃ B, w277309 B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : w427199 D.n ℤ), w277309 (k • A) = (k : ℚ) • w277309 A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := w096662 (by rw [z, z, h, show w277309 A = _ from e, smul_comm])
  have t := w245270.1 (hi d₀ d0)
  have t' := w245270.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : w217210 d₀ (d • B) 0 := w245270.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z w512847 using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg w277309 (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((w512847 i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def w138400 : Prop := u ∈ w784683 D p 3 ∧ ∃ w, C.w180751 τ y y' w ∧ w977758 w u
theorem w138400.X (h : w138400 C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem w138400.mul (h : w138400 C y y' u τ) (h' : w138400 C y' y'' v τ₂) : w138400 C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨w459576 k' k, _, C.mul _ _ _ _ _ _ _ m m', w502637 l' l⟩
theorem w138400.split (w488808 : ∀ y y' w, C.w180751 τ₂ y y' w → ∃ u ∈ w784683 D p 3, w977758 w u) (h : w138400 C y y' u τ) (m : C.w180751 (τ.trans τ₂) y y'' w) :
    ∃ v, w138400 C y' y'' v τ₂ ∧ w977758 w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, m768693, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ m768693 m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := w488808 _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, w196770 (w502637 l' l) fun N h => w245270.2 (by
    rw [mul_assoc, map_mul, w245270.1 (hi N h), map_one, mul_one])⟩
variable (e : w579524 D C p)
structure w161820 (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  w959335 : τ (C.ζ 3) = C.ζ 3
  w488808 : ∀ y y' w, C.w180751 τ y y' w → ∃ u ∈ w784683 D p 3, w977758 w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : w427199 e.s.N ℂ), w940399 D D d α → c.w662836 x y E →
    c'.w662836 x₁ (v159054 α y) E₁ → w138400 C y y' u τ → w138400 C (v159054 α y) (v159054 β y') u₁ τ → w342685 p β * u = u₁ * w342685 p α → c.w662836 (τ'.comp x) y' E' →
    c'.w662836 (τ'.comp x₁) (v159054 β y') E₁' → E₁ * v083616 α = k * E → E₁' * v083616 β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : w427199 D.n (w119390 p)), w138400 C y y' u τ → w138400 C z z' v τ → w929197 (3 * M) u v →
    w467740 e.w C (3 * M) 0 y z → w467740 e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem w161820.ex (G : w161820 e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : w427199 D.n (w119390 p), w138400 C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.w959335).1 y h; let ⟨u, k, l⟩ := G.w488808 _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem w161820.on (G : w161820 e τ τ') {c : w289150 e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.w662836 x y E) (h : w138400 C y y' u τ) :
    ∃ E', c.w662836 (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.w959335).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.w369873.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.w369873.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, w570223 g o'⟩
theorem w754797 (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : w237649 x x') : w237649 (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.v269580.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.v269580.1 (h f))
variable (h3 : 3 < p)
include h3
theorem w683180 (h : w977758 w a) (h' : w977758 w b) : a = b := w773678 v387606 h3 fun M l => w917721 (w125699 (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem w161820.w845128 (G : w161820 e τ τ') (m : C.w180751 τ y y' w) (l : w977758 w u) : w138400 C y y' u τ :=
  let ⟨_, k, l'⟩ := G.w488808 _ _ _ m; ⟨w683180 h3 l' l ▸ k, w, m, l⟩
theorem w161820.v957874 (G : w161820 e τ τ') (m : 0 < M) (c : M.Coprime p) (h : w138400 C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, w138400 C z z' v τ ∧ w929197 (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.w488808 _ _ _ h'
  have c' := (w915672 h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, w917721 (w125699 (l' _ m' c')) (w917721 (w818611 s) (l _ m' c'))⟩
theorem w472098 (l : w502244 w w' α β) (h : w977758 w u) (h' : w977758 w' v) : w342685 p β * u = v * w342685 p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : w427199 D.n ℤ, w977758 (fun _ => A) (w342685 p (w277309 A)) := fun _ _ _ _ => w608540
  have := w683180 h3 (w502637 h' (k A)) (w196770 (w502637 (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', w540772, w540772, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : w365847)
include fn
theorem w820982 (hk : w940399 D D d α) (h : w138400 C y y' u τ) (h' : w138400 C (v159054 α y) z' v τ) :
    ∃ β, w940399 D D d β ∧ z' = v159054 β y' ∧ w342685 p β * u = v * w342685 p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := w991203.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (w354353 α⁻¹ α y).symm.trans (by rw [w840396 hk, w221738])])
  have q := w472098 h3 s l l'
  have i : β' * β = 1 := w897329 (w632848 h3 k.1 (by
    rw [w439922, mul_assoc, q, ← mul_assoc, w472098 h3 s' l' l, mul_assoc, w753809 hk, w410623, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, w991203.2 ⟨d0, mul_eq_one_comm.1 i, g, g', w805287 s m h4, w805287 s' m' h5⟩, t, q⟩
theorem w330447 (t : w957932 y a z b) (h : w138400 C y y' u τ) (h' : w138400 C z z' v τ) : w957932 y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := w820982 h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem w528825 (f : e.w.w612089 τ ∨ e.w.w521768 τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (w488808 : ∀ y y' w, C.w180751 τ y y' w → ∃ u ∈ w784683 D p 3, w977758 w u) : w161820 e τ τ' := by
  refine ⟨co, nu, (e.w883369.fix τ f).1, w488808, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := w897329 (w632848 h3 j.1 ((w472098 h3 s l l₁).trans q.symm))
    exact e.w369873.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, w845128, x, E, o⟩ := e.w369873.cover M y c (w201943 s)
  obtain ⟨x', E', o', n⟩ := w041507 o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.w369873.sig τ τ' _ y y' w f co h a w845128
  have m' : 0 < 3 * M := by omega
  have c' := (w915672 h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (w245270.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (w151568 m' c' (w917721 (l' _ m' c') (w125699 (w917721 (l _ m' c') q))))
  exact w679049 r r' fun f => w754797 co nu n _
theorem w161820.comp (G : w161820 e τ τ') (G' : w161820 e τ₂ τ₂') : w161820 e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : w295602 D.n ℝ} {u v : w427199 D.n (w119390 p)}, w138400 C y y' u τ → w138400 C y y'' v (τ.trans τ₂) →
      ∃ v', w138400 C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.w488808 m; ⟨v', s, w683180 h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.w959335).trans G'.w959335,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' w443317 f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.w488808 m
    exact ⟨_, w459576 s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := w820982 h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (w632848 h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' w443317 (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.v957874 h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, w282462 h3 r'.1.1, mul_one] using
    w003214 (w396064.1 r'.1.2.2) (w917721 (w125699 (w769196 (fun _ => w367226 t.1) j)) q)
theorem w995517 (w488808 : ∀ y y' w, C.w180751 e.v.σ y y' w → ∃ u ∈ w784683 D p 3, w977758 w u) :
    (∃ τ', w161820 e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', w161820 e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : w161820 e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.w285451 _).2 ((nu _).trans_le ((e.w285451 _).1 a.2))) :=
    w528825 h3 fn (.inl fun x m => e.toLoc.v269580.2 ((e.v.fr x).2 ((e.w285451 x).1 m))) (fun _ => rfl) nu w488808
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, w528825 (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, w558873 h3 (w859955 g), fun M m _ => w818611 (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end w581521.w380013.A
