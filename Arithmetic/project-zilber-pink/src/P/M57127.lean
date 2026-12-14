import P.M06019
import P.M86032
import P.M54638

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Matrix w380013 w380013.K w380013.A w063846 MvPolynomial
open w933418 (w940399 v159054 v083616 w846758 w253276 w263970)

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L M N d k : ℕ} {a a' : w873598 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (w427199 D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : w427199 e.s.N B}
  {α : w427199 D.n ℚ} {y : w295602 D.n ℝ} {E E' : w387038 e} {κ : w427199 D.n (w119390 p)}
theorem v918797 {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 v387606.ne_zero)
theorem w708056 (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (v387606 (p := p)).ne_one (by simpa [z] using h))
theorem w841299 {ξ} {Γ : w427199 e.s.N ℂ} (o : a'.w662836 ξ y E') (h : w940399 D D d α) (u : (p : ℂ) ^ k • (E' * v083616 α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : w295602 e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : w427199 e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * v083616 α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : w427199 e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : w427199 e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, w233892 h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (v918797 (K := ℂ) (p := p) k) (congrFun (w458016 o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def w925012 (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : w427199 e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.w662836 x y E ∧ a'.w662836 x' (v159054 α y) E' ∧ (p : ℂ) ^ k • (E' * v083616 α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : w427199 e.s.N P} (T : w253276 a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem w159949 [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, w925012 k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, w729349, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, w729349, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // w925012 k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.w715738 x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, w512847⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using w512847 Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => w512847 _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem w366545 (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, w925012 k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    w925012 k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := w159949 T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => w213143 _ (w110703 T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.w715738 _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def w716966 (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : w427199 e.s.N P) : w380013.v667774 e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def w794481 : w427199 e.s.N (w380013.v667774 e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : w427199 e.s.N P)
theorem w867343 : (w716966 j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem w129346 (r) : w716966 j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem w039159 (r) : w716966 j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem w704190 : (w794481 a a').map (w716966 j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem v182749 {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem v881710 {n : ℕ} (f : P →+* B) : (1 : w427199 n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem w632515 {Γ : w427199 e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (v918797 N)], by
    rw [smul_smul, mul_div_cancel₀ _ (v918797 N)]⟩
theorem v500975 {α₀ o} (l : 0 < L) (h : w929197 L (w342685 p α₀) κ) : α ∈ w263970 e.w D L N o α₀ ↔ w940399 D D (p ^ N) α ∧ w929197 L (w342685 p α) κ ∧ (o → w846758 e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => w917721 (w480588 v387606 u) h, fun u => w557443 l (w917721 u (w125699 h))⟩)
variable {a a' : w873598 e (3 * M)} (w335936 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include w335936 m m'
theorem v537254 (o : Prop) [CommRing K] [Nontrivial K] (χ : w380013.v667774 e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → w846758 e.w D α) →
    w279396 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, w929197 (3 * M) (w342685 p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, w253276 a a' (w263970 e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, w925012 k (w263970 e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : w380013.v667774 e a a') ^ (2 * N) • 1) ((p : w380013.v667774 e a a') ^ k • w794481 a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, w929197 (3 * M) (w342685 p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.w369873.tg M w335936 a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := w632515 (k := k) t
  refine u (w716966 e.ι x x' Γ) ⟨w867343 .., α, (v500975 (w708056 w335936) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (w129346 ..).symm,
    funext fun r => (w039159 ..).symm, o, o', c1, ?_⟩
  rw [v182749, v182749, v182749, v182749, v881710, v881710, w704190, Matrix.mul_smul, Matrix.mul_one, c2]
theorem w884758 (o : Prop) {ξ w005195 Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → w846758 e.w D α) → w279396 e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ w005195 Γ f = 0) : ∃ α y, (o → w846758 e.w D α) ∧ w279396 e N a a' κ α y ξ w005195 Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := v537254 w335936 m m' o (w716966 e.ι ξ w005195 Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := w366545 T _ (w867343 ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (w129346 ..)
  obtain rfl : x' = w005195 := RingHom.ext fun r => (congrFun h2 r).trans (w039159 ..)
  obtain ⟨t1, t2, v⟩ := (v500975 (w708056 w335936) g).1 u
  rw [v182749, v182749, v182749, v182749, v881710, v881710, w704190, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (v918797 (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem v784864 (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : v017302 e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), w933418.v209447 a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := v537254 w335936 m m' False (w716966 j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := w159949 T (i.comp (w716966 j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (w129346 ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (w039159 ..))
  rw [v182749, v182749, v881710, RingHom.coe_comp, ← Matrix.map_map, w704190, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => w421428 i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    w421428 i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (v387606.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := v485645 i O
  obtain ⟨S, s, t⟩ := T.w236842 l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit w335936 m m' in
theorem w005232 : w790947 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ w335936 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := w884758 w335936 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := w884758 w335936 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    v784864 w335936 m m'⟩⟩

end w581521.w556393.w101995
