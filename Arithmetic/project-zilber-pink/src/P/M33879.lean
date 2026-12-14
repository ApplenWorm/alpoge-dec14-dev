import P.M25740
import P.M30939

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 MvPolynomial
open w933418 (w940399 v159054 v083616 w289150 Over)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' N d : ℕ} {a a' : w289150 e.w 𝒞 e.s L}
  {b b' : w289150 e.w 𝒞 e.s L'} {κ κ' : w427199 D.n (w119390 p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : w427199 e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : w427199 D.n ℚ}
theorem w820787 (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem w440814 (β : A →+* B) (h : v017302 e N a a' κ j x x' Γ) : v017302 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [w820787, h f t, map_zero]
theorem w093955 (β : A →+* B) (i : Function.Injective β) (h : v017302 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    v017302 e N a a' κ j x x' Γ := fun f t => i (by rw [← w820787, h f t, map_zero])
theorem w746789 (β : A →+* B) (h : w760293 e N a a' κ j x x' Γ) : w760293 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [w820787, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem w054314 {β : A →+* B} (s : v795985 p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem w486999 (P : w590302 p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem w724033 (P : w590302 p A) (h : w760293 e N a a' κ j x x' Γ) : v017302 e N a a' κ j x x' Γ := fun f t =>
  w486999 P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem w359497 (h : v017302 e N a a' κ j x x' Γ) : w925180 e.H e.μ Γ := (w813319 e.tow681938).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (w952282 e.tow681938 (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem w572866 (c : w929197 L κ κ') (h : w760293 e N a a' κ j x x' Γ) : w760293 e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, w206640.2 fun q => (w206640.1 u.2.1 q).trans (w206640.1 c q), u.2.2⟩
theorem w500788 (n : ¬ (p : A) ∣ 1) (h : w760293 e N a a' κ j x x' Γ) : ∃ α, w940399 D D (p ^ (2 * N)) α ∧ w929197 L (w342685 p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem w340245 (l : L' * d ^ 2 ∣ L) (h : w940399 D D d α) (h' : w940399 D D d α') {u v : w427199 D.n (w119390 p)} (c : w929197 L u v) :
    w929197 L' (w342685 p α' * u * w342685 p α⁻¹) (w342685 p α' * v * w342685 p α⁻¹) := w206640.2 fun q => by
  have := w252948 q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((w228848 h').mul ((w206640.1 c q).mono (w631263 q l)) (by positivity) (by positivity)).mul (w228848 (w991288 h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ w784683 D p 3) (m' : κ' ∈ w784683 D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (w166225 : 3 ∣ L') (h : w940399 D D d α)
  (h' : w940399 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * w342685 p α = w342685 p α' * κ)
include h3 m m' c l w166225 h h' o o' t
theorem w829639 {β y ξ w005195 Γ} (u : w279396 e N a a' κ β y ξ w005195 Γ) :
    w279396 e N b b' κ' (α' * β * α⁻¹) (v159054 α y) (ξ.comp η) (w005195.comp η') (g'.1.map w005195 * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have w166225 := w166225.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := w121208 h3 w166225 o w
  obtain ⟨F', z', s'⟩ := w121208 h3 w166225 o' w'
  have t1 : w342685 p α' * κ * w342685 p α⁻¹ = κ' := by rw [← t, mul_assoc, w735497 h, mul_one]
  have c1 := w340245 l h h' cg
  have c2 := w340245 l h' h (w206640.2 fun q => w291191 (w206640.1 cg q) (norm_nonneg _) (w753809 k) (w282462 h3 m.1)
    ((w228848 (w991288 k)).mono (by rw [Nat.cast_pow, norm_pow, w951349 v387606, one_pow, inv_one])) (w396064.1 m.2.2 q))
  have t2 : w342685 p α * κ⁻¹ * w342685 p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, w803080 h', inv_eq_left_inv (w735497 h), mul_assoc]
  rw [t1, ← w439922, ← w439922] at c1
  rw [t2, ← w439922, ← w439922] at c2
  refine ⟨w356084 (mul_right_comm d _ d ▸ w138600 (w138600 h' k) (w991288 h)) (c.mul_left c)
    (fun q => (w206640.1 c1 q).w471698 (w968726 q _) (w367226 m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (w518282 h), ← mul_assoc]
    exact (w206640.1 c2 q).w471698 (w968726 q _) (w396064.1 m'.2.2 q)
  · rwa [w354353, w081288 h, w354353]
  · refine w525376 h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), w137143, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← w728465, ← w728465, mul_assoc _ α⁻¹, w840396 h, mul_one]
theorem w737122 (u : w760293 e N a a' κ j x x' Γ) : w760293 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → v667774 e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : w427199 e.s.N (v667774 e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ w005195 Γ' ⟨d', γ, γ', τ, w, r1, r2, w080042, w773159, w126696, w884570, w597132, w969214, w841389⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, w138600 h r2, w138600 h' w080042, by rw [w773159, w354353], w126696, w884570, w597132, w969214, ?_⟩
    (w829639 h3 m m' c l w166225 h h' o o' t v)).trans (k _ e.ι ξ w005195 Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, w840396 h, one_mul, mul_assoc, w841389, mul_assoc]
omit h3 m m' c l w166225 h h' o o' t
theorem w436895 : w433442 := w377627.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨w440814 β, w093955 β, fun s r h i f t =>
  w054314 s r i _ (w820787 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => w746789 β h, fun P => ⟨w724033 P h, w359497 (w724033 P h)⟩,
    fun _ c => w572866 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l w166225 m k k' o o' t => w737122 h3 m m' c l w166225 k k' o o' t h⟩⟩

end w581521.w380013.X
