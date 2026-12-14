import P.M61038

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
open w692049 (w277309)
open w476069.w413174 (w147120)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L M N N' d : ℕ} {r : w682062 e.toLoc} {𝔞 : w691908 r N}
  {P P' Q Q' : w300491 e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : w427199 e.s.N A}
theorem w791687 (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, w940399 D D (p ^ j) α ∧ w929197 M (w342685 p α) κ ∧ w342685 p α ∈ w784683 D p 3) :
    κ ∈ w784683 D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (w991203.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ v387606.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → w427199 D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, w277309 Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (w991203.1 (u M s)).2.2.2.2.2
    choose Z w512847 using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • w277309 (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (w512847 a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show w277309 1 + w277309 _ = _ by
      rw [w086039, w418333, hB, this, mul_add, w840396 (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := w803080 (p := p) (u M₀ c₀) ▸ w520097 h3 (w M₀ c₀)
  rw [← one_mul κ, ← w735497 (u M₀ c₀), mul_assoc]
  refine w459576 (w M₀ c₀) (w558873 h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, w731638, -⟩ := w991203.1 (w138600 (w991288 (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := w728312 (w991203.2 ⟨one_pos, g1, g2, w731638, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (w518282 (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (w915672 h3) (w439922 (p := p) _ _ ▸ w459576 i (w M' s'))
  exact ⟨γ, m, w206640.2 fun z => by
    rw [← q, w439922]
    exact (w238908 (norm_nonneg _)).w040872 ((w206640.1 (v M' s') z).mono (w631263 z l)) (norm_nonneg _) (w367226 i)
      ((w206640.1 (v M' s') z).symm.w471698 (w968726 z _) (w367226 (w M' s')))⟩
theorem w651492 (h : w300119 e N Γ) (h' : w300119 e N' Γ') : w300119 e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem w556983 (h : w300119 e N Γ) (τ : A →+* B) : w300119 e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem w069746 (t : IsUnit (2 : A)) (h : Γ ∈ w476069.G e.H ⊤ ⊤) : w300119 e 0 Γ := fun _ _ _ f =>
  ⟨_, w147120 f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem w994273 : w300119 e 1 (w237790 p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 v387606.ne_zero
  ⟨_, w476069.w202949 (w476069.w553200 (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [w449680, w237790, w692049.w555103.w857491, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (w858843 e.tow681938 i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem w695322 {φ : A →+* A} (h : w300119 e 1 Γ) (N : ℕ) : w300119 e N (w072818 φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact w651492 (w556983 i φ) h
def w322545 (e : w579524 D 𝒞 p) : Prop := ∀ k : w427199 e.s.N e.W, Lie.v298013 e.H.L k → e.C (k.map e.W.subtype) ∈ w476069.G e.H ⊤ ⊤ → k ∈ w476069.G e.H ⊤ ⊤
theorem w566004 (k : w820043 w613442) (aut : w476069.w781405) : w820043 w322545 := (k.v873474 ((w688903 aut).v873474 (w688903 w476069.w175995))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := w638869 (e := e) κ.w644784 l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.w113447 κ.w518100).v224196
  have w := u _ o
  have w' := u ℂ (w638869 κ.w644784 l j fun _ => trivial)
  rw [(v _ ⊤ (w638869 κ.w644784 l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (w638869 κ.w644784 l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (w835229 (Λ := ⊤)).1
  have q : ∀ {δ : w427199 e.s.N ℤ} {k k₀ : w427199 e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (w179757 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, w147120 j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (w147120 j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact w766342 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def w539071 (e : w579524 D 𝒞 p) : Prop := ∀ d (α : w427199 D.n ℚ) y (E : w387038 e), w940399 D D d α → w342685 p α ∈ w784683 D p 3 → w933418.Frame e.s y E →
  ∃ g : w427199 e.s.N ℂ, g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * v083616 α = g * E
theorem w517852 (r : w682062 e.toLoc) (G : w427199 e.s.N (w413510 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.w836620 ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← w374736, ← w374736, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (w824616 r) _).symm
namespace w613442
variable (κ : w613442 e)
include κ
theorem w612557 {F : Type} [CommRing F] (j : e.W →+* F) {g h : w427199 e.s.N F} (u : g ∈ w476069.G e.H ⊤ ⊤) (v : g * h ∈ w476069.G e.H ⊤ ⊤) :
    h ∈ w476069.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem w567288 {F : Type} [CommRing F] (j : e.W →+* F) {g h : w427199 e.s.N F} (u : g ∈ w476069.G e.H ⊤ ⊤) (v : h * g ∈ w476069.G e.H ⊤ ⊤) :
    h ∈ w476069.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem w731930 (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.w113447 κ.w518100).map j).v224196
theorem w009860 {γ : w427199 e.s.N e.W} {h h'} (u : h ∈ w476069.G e.H ⊤ ⊤) (u' : h' ∈ w476069.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : w300119 e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => w486999 κ.w518100 fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, v387606.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.w763547 u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, w147120 (IsFractionRing.lift i) v224196 (fun _ _ => trivial) (mul_mem (κ.w763547 u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (w599590 : w084715 e)
include w599590
theorem w241234 (u : 𝔞.b ∈ w476069.G e.H ⊤ ⊤) : w300119 e N 𝔞.Γ ∧ w300119 e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : w427199 e.s.N (w413510 1 e.W), w231902 e.H ⊤ k ∧ k.map constantCoeff = 1 → w300119 e 0 k := fun k h => w069746 (κ.w731930 C) (w599590 _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : w427199 e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : w300119 e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.w009860 (N := 1) w.1 (mul_mem u (w620125 w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := w994273 (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.w612557 f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 v387606.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← w769529 (w433939 b.1)]
  exact ⟨zero_add N ▸ w651492 (n β' (h β' (by simp))) (w556983 (κ.w009860 w.1 w'.1 t) C), w651492 w994273 (w651492 (w651492
    (w556983 (n _ ⟨w860305 b.1, by rw [w769529 (w433939 b.1), b.2, inv_one]⟩) _) (w556983 g C)) (n α (h α (by simp))))⟩
theorem w134997 {u v : w427199 e.s.N e.w.V} (a : w231902 e.H ⊤ u) (b : w231902 e.H ⊤ v) (c : w476069.w095252 (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ w476069.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ w476069.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (w433939 b), Matrix.map_mul]
  refine mul_mem (w147120 _ (κ.w731930 e.ι) (fun _ _ => trivial) (w599590 _ e.ι _ (w939312 a (w860305 b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (w433939 b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end w613442
theorem w567620 (κ : w613442 e) {g b h : w427199 e.s.N e.K} (u : g ∈ w476069.G e.H ⊤ ⊤) (N : ℕ) :
    e.w539019 (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.w539019 b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.w539019, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.w763547 (w620125 u)).2.1, mul_one, mul_assoc, Loc.w539019]
theorem w351016 {a : w289150 e.w 𝒞 e.s L} {x h k} (w : w535948 a P x h k) (g) : w535948 a (P.v099498 g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, v338785 _ g, Matrix.mul_assoc]⟩
theorem w424007 (κ : w613442 e) (w042884 : w943955 (rfl : w049651 = w820043 _) e) (s : 𝔞.v568754 P Q) {g} (u : g ∈ w476069.G e.H ⊤ ⊤) :
    ∃ 𝔟 : w691908 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.v568754 (P.v099498 g) (Q.v099498 g) := by
  have w : ∀ h G, e.w696482 ⊤ 𝔞.b h G → e.w696482 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (w567620 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, w196953 P h 𝔞.b → w196953 (P.v099498 g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (w042884.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (w567620 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, w731638, w969539, z, k, z', k', w120277, w393090, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', w911472 t g, w911472 t' g, g1, g2, w731638, w969539, z, k, z', k', w120277, w393090, ⟨T.1, w351016 T.2 g⟩,
    ⟨T'.1, (w567620 κ u N).symm ▸ w351016 T'.2 g⟩, l⟩

end w581521.w380013.X
