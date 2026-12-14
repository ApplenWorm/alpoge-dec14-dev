import P.M58129

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.v132643.G
open Matrix Complex MvPolynomial w581521.w964983 w581521.w964983.P w581521.w397618
open w581521.v783488 (w122178)
open w933418 (w940399 v159054 v083616 w277309)
variable {D D' : w063846} {c : w122178 D} {Y : w947202} {w344810 : w120082} {T : w534253} (K : (w996675 c Y w344810).w528174 T)

theorem w339465 (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem w971033 (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem w659460 {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ w020710.v080436 M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.w499190 M, (K.g.symm g).1.1 = w277309 γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (w020710.v509008.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := w020710.v509008.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def w125843 (y : w295602 D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, w350410⟩
theorem w056166 {y : w295602 D.n ℝ} (h : y ∈ D.X) : w125843 y = ⟨y, h⟩ := dif_pos h
def w215611 (J : w861890 (D := D) (D' := D) 1 1) (n : c.N = w293545 D.L D.y₀) : w057085 T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((w354531 D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (w971033 K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact w971033 K x'⟩, fun ⟨s, e⟩ => by rw [e, w339465]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (w160565 (K.g.symm g)).v475459,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (w971033 K x), T.w067924, w339465, ← w339465 K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => w659460 K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, w125843 y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, w056166 h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (w056166 ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [w056166 h])),
      k.trans (congrArg (· ^ _) (w436519 c Y _ _))⟩⟩
  w357546 M i f p := by
    have q : ∀ {f} (m : f ∈ D.w414667), (w996675 c Y w344810).w387038 (w020710.v080436 M) (T.k * i) (mk m) ↔ D.w387038 M (T.k * i) f := fun m =>
      w170227 c Y w344810 w020710 J m fun y => by rw [w221738, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.w357546 _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (w659460 K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [w056166 h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.w499379
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [w056166 y.2])
    refine (q (w887782 (w473002 Finset.univ fun z => (w902096 D).smul_mem (w408523 (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((w795995 _ h).trans (hF _ _)).symm))).1 fun (g : w354531 D) m => (w365014 c Y w344810 g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (w436519 c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.w231077 (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (w659460 K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem v258651 (J₁ n) {α β j} (h : w813652 D D' α β) (J : w861890 α j) (C : D'.v410370) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : v568754.w654877 D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (w215611 K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((w215611 K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (v159054 α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := w763651 c Y w344810 h J C p d wt
  obtain ⟨m, ε, m1, w066881, w894543, w258653, E, w743280⟩ := K.w457948 _ _ _ _ _ e b k
  replace w066881 := fun y i => (w066881 y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, w617143, w020316⟩ := w624951.P.v418731 ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.v509008, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (w971033 K x)).trans
      ((m.w617143 i _ _).trans ?_)⟩, w894543, w258653⟩, ζ, (w617143.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (w056166 q)).trans (w066881 ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [w066881, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have w702372 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, w207706⟩ := w743280 σ _ _ (fun b t => w624951.P.w057925 (w020316 _ (.inr ⟨b, t, rfl⟩)) a) (w083164 c Y w344810 h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := w708655 ((C.ex M σ p d (w624951.P.w057925 (w020316 _ (.inl rfl)) a)).2 _ _ v t (w234091.w917721 t' r)).2.2 ((map_ne_zero σ).2 (w702372 y)) (w702372 y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := w207706 N A t (fun γ m => (h.v509008.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem w677957 (Y : w947202) : w467242 := fun w731930 w344810 w589363 => by
  have w210497 : ∀ {D D' : w063846} {α β}, w813652 D D' α β → ∃ j, w861890 α j ∧ (D = D' → α ≍ (1 : w427199 D.n ℚ) → j = 1) := fun h =>
    h.v475459.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := w589363 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : w063846, w861890 (D := D) (D' := D) 1 1 := fun D => (w210497 w020710).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : w063846} {α β j}, w813652 D D' α β → w861890 α j → ∀ (C : D'.v410370) {M w}, 0 < M → 3 ∣ M → v568754.w654877 D' M (C.θ M) w → ∀ e,
      ∃ (c : w122178 D) (T : w534253), c.N = w293545 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((w996675 c Y w344810).w528174 T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.w130284 D) (Y.w130284 D')
    obtain ⟨_, θ, -, -, m⟩ := w763651 c Y w344810 h J C p d wt
    obtain ⟨T, k⟩ := w731930 (w996675 c Y w344810) _ ⟨⟨_, w, _, e, θ, m.tow053045, rfl⟩, v111333 c Y w344810 h J C⟩
    have := (Y.w599009 D D' α ⊤ _ h.v939934 w964983.v715206.w831843).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.w457948 ⊤ D.y₀ = w293545 D.L D.y₀ by rw [w063846.w457948, show w398963 (⊤ : w508236 D.n) = ⊤ from top_unique fun _ _ => L.w889875, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ w350410)).1.trans this), k⟩
  refine ⟨fun D l D' C α M w702372 h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, w813652 D (D' i) (α i) β)
    choose j J _ using fun i => w210497 (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, w702372⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, w702372⟩)
    exact ⟨T, w215611 K (J₁ D) n, fun i => (v258651 K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key w020710 (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := v258651 K (J₁ D) n w020710 (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [w221738, mul_comm])⟩

end w581521.v132643.G
