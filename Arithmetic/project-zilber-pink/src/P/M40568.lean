import P.M76765

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing
open w933418 (w940399 v159054 v083616 w289150 Over)
open w476069.w413174 (w147120)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' M d : ℕ} {a : w289150 e.w 𝒞 e.s L}
  {a' : w289150 e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : w427199 D.n ℚ} {P P' Q : w300491 e} {b h h' : w427199 e.s.N e.K}
  {G G₀ k : w427199 e.s.N e.W} {x : a.R →+* e.W}
theorem w184875 (h3 : 3 < p) (l : 3 ∣ L) (u : w940399 D D d α) (o : Over a a' η g α) (w : w535948 a P x h k) (y : P'.y = v159054 α P.y)
    (z : P'.E * v083616 α = P.E) : w535948 a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := w121208 h3 l o w
  refine ⟨E', y ▸ w', w525376 u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, w137143, mul_one])).trans
    (v338785 e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem w120384 (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.w662836 (e.ι.comp x) P.y E)
    (w : w535948 a' P (x.comp η) h k) : w535948 a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, w918133 h3 l' (w463428 h3 l o v) w, Matrix.map_mul, ← mul_assoc, v338785 _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem w381194 (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : w697109 e.w836620 G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, w001912]
  simp only [mul_assoc]
theorem v224196 {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem w620125 (u : h ∈ w476069.G e.H ⊤ ⊤) : h.map e.σ ∈ w476069.G e.H ⊤ ⊤ := w147120 e.σ.toRingHom v224196 (fun _ _ => trivial) u
theorem w674759 (u : h ∈ w476069.G e.H ⊤ e.W.toSubring) : h ∈ w476069.G e.H ⊤ ⊤ := w147120 (.id _) v224196 (fun _ _ => trivial) u
theorem w741754 (u : b ∈ w476069.G e.H ⊤ ⊤) (w : e.w696482 ⊤ b h G) (N : ℕ) : e.w696482 ⊤ b (e.w539019 b N h) (G.map (e.w836620 ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (w620125 i.1), w215020 w.2.1 _, ?_⟩
    rw [← w374736, w001912, mul_assoc, ← Matrix.map_mul, Loc.w539019, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem w065145 (t : Eq P Q) (f : w196953 P h b) : w196953 Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, w875217 t w⟩
theorem w962608 (f : w196953 P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ w784683 D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem w861810 (f : w196953 P h b) : P.v364617 := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def w084715 (e : w579524 D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : w427199 e.s.N A),
  w231902 e.H ⊤ g → w476069.w095252 (maximalIdeal A) g 1 → g ∈ w476069.G e.H ⊤ ⊤
theorem w381013 (w : w460388) (n : w738652) : w820043 w084715 := (w688903 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (w638869 w l j fun _ => trivial)
def w943955 {X : Prop} {S : w218171} (_ : X = w820043 S) (e : w579524 D 𝒞 p) : Prop := S e
namespace w613442
variable (κ : w613442 e)
include κ
theorem w293848 (u : h ∈ w476069.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : w697109 e.w836620 G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 v387606.ne_zero), (κ.w763547 u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, w001912] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem w187917 (f : w196953 P h b) (w : e.w696482 ⊤ b h G₀) (u : P.a ∈ w784683 D p 3) (c : M.Coprime p) {a : w289150 e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.w662836 x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ w535948 a P x₀ h k ∧ w773156 a e.w836620 G₀ x₀ k := by
  obtain ⟨k, mk, w331580, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, w075445⟩ := κ.w327204 mk
  have W₀ : w535948 c₃ P x₃ h k := w627938 κ.v371353 t u
  have F₀ : w773156 c₃ e.w836620 G₀ x₃ k := ⟨φ, l, w075445, fun i j s => Subtype.ext (w331580 i j s), G, fb, κ.w293848 w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have w166225 := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, w737203, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := w548916 (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (w089934 (w399798 c)) (w035550 o)
    ((w221738 P.y).symm ▸ w737203)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.w369873.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.w503832 h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.w503832 h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => w644635 _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, w184875 κ.v371353 w166225 w150567 v (w120384 κ.v371353 w166225 w166225 v₂ o₂ (w120384 κ.v371353 w166225 dvd_rfl v₁ o₁ W₀)) (w221738 _).symm
    (by rw [w501138, Matrix.mul_one]), κ.w212416 h₂ κ.w518100 κ.w271016 ha c1 w150567 v ((κ.w056275 h₂ κ.w518100 κ.w271016 h₁ c1 w150567 v₂).2
      ((κ.w056275 h₁ κ.w518100 κ.w271016 t.1 c1 w150567 v₁).2 F₀))⟩
theorem w171003 (f : w196953 P h b) : ∃ G, e.w696482 ⊤ b h G := by
  obtain ⟨k, mk, w331580, w005041, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, w075445⟩ := κ.w327204 mk
  obtain ⟨g, w412269, s⟩ := κ.w717462 t.1 κ.w518100 κ.w271016 ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [w769529 (w433939 w075445), mul_assoc, (κ.w763547 (w674759 mk)).1, mul_one]
  have q := (κ.w113447 κ.w518100).w169585 (p := p) (w384863 (g := k) (fun i j s => Subtype.ext (w331580 i j s)) e.w836620)
  refine ⟨k.map e.w836620 * G * k⁻¹, i ▸ mul_mem w005041 (w769529 (w433939 w075445) e.W.subtype ▸ w674759 mk'),
    ⟨_, w939312 (w939312 ((κ.w113447 κ.w518100).w852985 κ.w518100.1 (w179757 w075445 _) q) w412269) (w860305 w075445), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ w381194 z (w665366 (nonsing_inv_mul_cancel_right _ _ (w433939 w075445)) (w433939 w075445))⟩
variable (red : w943955 (rfl : w883958 = w820043 _) e) (w042884 : w943955 (rfl : w049651 = w820043 _) e)
include w042884
theorem w639232 (f : w196953 P h b) : b ∈ w476069.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (w042884.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (w674759 u) (w476069.w202949 (w476069.w553200 _ trivial trivial)))) (κ.w763547 (w620125 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.w763547 (w620125 m.1)).1, mul_one, ← mul_assoc, (κ.w763547 m.1).1, one_mul] at this
include red
theorem w017451 (f : w196953 P h b) {θ} (m : θ ∈ e.w611110) : w196953 (P.v475459 θ) h b := by
  obtain ⟨k, mk, w331580, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (w042884.2 P _ b w).2.2.1 θ m
  obtain ⟨w005041, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.w763547 w005041).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (v338785 _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', w318516 w331580 fun i j l => Subtype.ext
    (w304167 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ w990750.w906533) i j l), mul_assoc h k k' ▸ w'⟩
omit w042884
theorem w212131 (w599590 : w084715 e) (m : w704268 P h b) (s : e.w660190 h h') (w : e.w696482 ⊤ b h' G) : ∃ Q, w625294 P Q ∧ w196953 Q h' b := by
  obtain ⟨w005041, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, w075445⟩ := κ.w327204 mk
  have cm := w665366 (κ.w293848 w005041 z w.2.2) (w433939 w075445)
  obtain ⟨g, w412269, rfl⟩ := w.2.1
  obtain ⟨g₁, w956527, s⟩ := κ.w717462 t.1 κ.w518100 κ.w271016 ⟨φ, l, fb⟩
  have w656176 := κ.k.w656176 _ _ _ (w990750.w219399 e t.1 l) _ _ _ x (κ.v592540 κ.w518100)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := w656176.2 _ (w860305 w075445) fun i j q => w559729.v040221 κ.w271016 (fun a h => Ideal.mem_span_singleton.1
    ((κ.w894606 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.w836620 * w237790 p e.H e.μ e.W = w237790 p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (w433939 w956527)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (w858843 e.tow681938 j); omega⟩
      rw [w237790, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.w518100.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := w656176.1 Z lo
  obtain ⟨w959806, w234395⟩ := κ.w609755 t.1 (κ.v592540 κ.w518100) m (w102200 ty)
  have ae := (κ.w113447 κ.w518100).w107602 (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := w318516 f (v165967 f' (w433939 (w939312 w959806 ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 ae)] at f
  have w117776 : Y⁻¹.map e.W.subtype ∈ _ := w769529 (w433939 w959806) e.W.subtype ▸ (κ.w327204 (w147120 e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.w113447 κ.w518100).w042391)) (fun w _ => w.2) (w599590 _ (.id _) Y w959806 (κ.w894606 ▸ w234395)))).1
  obtain ⟨Q, w293067, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (w382937 _ _).1 (w445489 m _ κ.v387518.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', w551588⟩ := κ.w901181 t.1 κ.w518100 κ.w271016 x'
  refine ⟨Q, ⟨w293067, c, _, _, _, φ, p, _, ?_, t', ?_, w378780 ty e.ι (w630808 _)⟩, _, mul_mem mk' w117776, ?_, ?_⟩
  · rwa [← w591178, ← v338785, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (w433939 w959806), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.v371353
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast v387606.one_lt)) (by omega)
  · rw [← w769529 (w433939 w075445), ← Matrix.map_mul]; exact w384863 f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.w763547 (w674759 mk)).1, one_mul]
    exact ⟨mul_mem w005041 (w674759 w117776), c, x', t', φ', G', l', w551588, w381194 z
      (w665366 (κ.w555284 t.1 κ.w518100 κ.w271016 ⟨φ, l, fb⟩ ⟨φ', l', w551588⟩ (w102200 ty)) (w433939 w959806))⟩
end w613442
theorem v072991 (k : w820043 w613442) : w228005 := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.w503832 ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.w187917 f w u c ha⟩
theorem w000942 (k : w820043 w613442) (w599590 : w820043 w084715) (red : w883958) (w042884 : w049651) : w597563 := (k.v873474 (w599590.v873474 (w820043.v873474 red w042884))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.w171003 f, fun _ t => w065145 t f, fun _ => κ.w017451 r s f,
    fun N _ _ w => w741754 (κ.w639232 s f) w N⟩, fun _ _ => κ.w212131 r n⟩

end w581521.w380013.X
