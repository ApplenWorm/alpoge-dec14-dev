import P.M31397
import P.M93594

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A MvPowerSeries IsLocalRing
open w559729 (w179757 w860305 w433939 w939312 w835229 w384863 w318516 v165967 w769529 w449680)
open w990750 hiding w993321
open w933418 (w940399 v159054 v083616 w289150)
abbrev w977862 {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (_ : w632955 Q) {D : w063846} {C : D.v410370} {p : ℕ}
  [Fact p.Prime] (e : w579524 D C p) : Prop := Q e 0
abbrev w384032 {Q : ∀ (_ : ℕ) {n l : ℕ}, w692049.w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop} (_ : w280016 Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : w063846} {𝒞 : D.v410370} {p N N' m : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {P Q : w300491 e} {Λ : w476069.v574918 e.l} {h h' h₃ b : w427199 e.s.N e.K}
  {r : w682062 e.toLoc} {G G' Γ k k' : w427199 e.s.N (w413510 m e.W)} {G₀ γ : w427199 e.s.N e.W} {ε : w413510 m e.W →+* e.w.V} {φ : w413510 m e.W →+* w413510 m e.W}
theorem w663732 : Function.Injective (w364621 e) := Matrix.map_injective Subtype.val_injective
theorem w884060 (u : h ∈ w476069.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (w067874 e.hH.1 u).2.1
theorem w032466 (x : e.w660190 h h') : e.w660190 h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (w067874 e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (w884060 (w193338 a))]⟩
theorem w063916 (x : e.w660190 h h') (y : e.w660190 h' h₃) : e.w660190 h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem w807369 (x : e.w660190 h h') : e.w660190 (e.w539019 b N h) (e.w539019 b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, w620125 (.inr rfl) a, by rw [Loc.w539019, Loc.w539019, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem w830067 (x : e.w698149 Λ e.μ b h) : b ∈ w476069.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ w476069.G e.H Λ e.W.toSubring → k ∈ w476069.G e.H Λ ⊤ := fun c =>
    w785948 two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := w620125 (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (w476069.w202949 (w476069.w553200 e.μ (u := e.ϖ) trivial trivial))) (t c'))) (w067874 e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (w884060 s), mul_nonsing_inv_cancel_left _ _ (w884060 a)] at this
theorem w741754 (u : b ∈ w476069.G e.H Λ ⊤) (w : e.w696482 Λ b h G₀) : e.w696482 Λ b (e.w539019 b N h) (G₀.map (e.w836620 ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := w452833 ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.w539019, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem w133790 (w : e.w696482 Λ b h G₀) : e.w696482 ⊤ b h G₀ := ⟨w193338 w.1, w071384 w.2.1, w.2.2⟩
theorem w679128 {G G' Γ} (o : w051209 e.toLoc r Λ N b h h' G G' Γ) : w051209 e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, w133790 w, w133790 w', q, ⟨⟨w071384 s.wn.1, w071384 s.wn.2⟩, w689350 s.up, s.w067924⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨w993321 (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def w367192 : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def w313887 : Prop := ∀ ε, w367192 ε → ∃ g ∈ w476069.G e.H Λ (⊤ : Subring ℂ), w321856 e (G.map ε) = (p : ℂ) ^ N • g
theorem w313887.mul (a : w313887 N Λ G) (b : w313887 N' Λ G') : w313887 (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem w313887.v099498 (w : w090729 p e.w836620 φ) (a : w313887 N Λ G) : w313887 N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (v387606 (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.w836620 x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem w211624 (u : h ∈ w476069.G e.H Λ ⊤) (q : w364621 e γ = (p : e.K) ^ N • h) : w313887 N Λ (γ.map (C : _ →+* w413510 m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, w785948 two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← w104684, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem w313887.w684781 (w : w090729 p e.w836620 φ) (a : w313887 1 Λ G) (b : w313887 N Λ Γ) : w313887 (2 * N) Λ (w684781 φ G Γ N) := by
  have u : ∀ n : ℕ, w313887 N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ w313887 n Λ (w072818 φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [w072818, v881710, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.v099498 w :), (ih.2.v099498 w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : w199358 e) (w603763 : w300258)
include E
theorem w271016 : Lift p e.w836620 := (E.w644784.2 p e.toLoc).2.2.2.1
theorem w226929 {Y : w427199 e.s.N e.w.V} (a : w231902 e.H Λ Y) (c : w476069.w095252 (maximalIdeal _) Y 1) : w321856 e Y ∈ w476069.G e.H Λ ⊤ :=
  let ⟨_, w320304, w145921⟩ := E.G; (E.v905798 e.ι (w320304.w305471 (map_natCast e.ι _ ▸ w145921.map e.ι) a c)).2.2 _
theorem v115716 {G G' Γ h₁ h₂} (o : w051209 e.toLoc r Λ N b h h' G G' Γ) (x : e.w660190 h₁ h) (y : e.w660190 h' h₂) : e.w117227 N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.w942977.1 x
  obtain ⟨j', -, rfl⟩ := E.w942977.1 y
  have u : (p : e.K) ^ N • h' = h₁ * w364621 e j * w364621 e γ' := w559729.w766342 (w490573.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, w104684, v881710, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * w364621 e j')) = w364621 e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ w884060 w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem w499225 (Δ : v930162 Λ P) : w090729 p e.w836620 Δ.a.φ := ⟨E.v204373, w271016 E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem w632731 {w120220 : w711959} (nb : w384032 w120220 e.toLoc) (Δ : v930162 Λ P) (φ i) : w373940 e.H Δ.a (e.v157470 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, w207706, w816711⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.w332229
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.w836620 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (w219399 e u.1 f) (w499225 E Δ)
    ⟨1, (E.K Λ).v122109 o (w612098 v387606 E.v371353 o.pad.1) Δ.a.φ, (one_mul _).symm⟩ w207706 (w832757 w816711 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (w244202 (w271016 E) (E.w644784.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem w107965 {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : v974137 (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (w891602 (x := e.ι) (x' := ε.comp C) v387606 (w271016 E) (E.w644784.2 p e.toLoc).2.2.2.2.1.2 (fun z h => v750018 (w619158 E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => v456779.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include w603763
theorem w279399 (a : w231902 e.H Λ k) (u : w364621 e (k.map constantCoeff) ∈ w476069.G e.H Λ ⊤) : w313887 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := w211624 (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := w179757 (w179757 (w179757 a constantCoeff) C) ε
  have n := w305471 w603763 v387606 E.v204373 (w271016 E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (w226929 E (w939312 (w179757 a ε) (w860305 a')) fun i j => ?_) g1, ?_⟩
  · rw [← v754230 a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (w433939 a')]
theorem w414988 (u : b ∈ w476069.G e.H Λ ⊤) (a : w102026 p e.H e.μ Λ G) (w : e.w696482 Λ b h (G.map constantCoeff)) : w313887 1 Λ G := by
  have s := mul_mem u (w620125 (.inl rfl) w.1)
  have := w211624 (m := m) (N := 1) (mul_mem (w067874 e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (w884060 s)]; rfl : w364621 e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := w179757 (w179757 a constantCoeff) (C : _ →+* w413510 m e.W)
  have := this.mul (w279399 E w603763 (w939312 (w860305 a') a) (by
    rw [Matrix.map_mul, w769529 (w433939 a')]
    exact (congrArg (w364621 e) (v599770 (w179757 a constantCoeff))).symm ▸ (map_one (w364621 e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, w449680, w449680, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 a')] at this
theorem w332229 (w419095 : ∀ P Q : w300491 e, w625294 P Q → w625294 Q P) (Δ : v930162 Λ P) (m : w704268 P h b) : Δ.k.map constantCoeff ∈ w476069.G e.H ⊤ ⊤ ∧
    e.w660190 h Δ.h ∧ e.w696482 Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, w207706, w816711⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.w332229
  have q := v337716 w603763 v387606 (w499225 E Δ)
  have a := w179757 (⟨f1, fun _ _ _ => trivial⟩ : w231902 e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.w383109 m
  obtain ⟨_, _, v, w733626⟩ := w622779 E.v371353 u (w419095 _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, w630743, m'⟩ := E.w702260 m w916645 ((congrArg (w588642 · Δ.c _ _) (w578897 P)).mpr v)
  rw [w578897] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (v014755 u.1) _ _ _ _ _ E.v592540 (E.v144078 w733626)).1
  have z : Δ.h * w364621 e (Δ.k.map constantCoeff) = h * w364621 e j * w364621 e Y :=
    w337954 ((map_mul _ _ _).trans ((E.w432474 (w419095 _ _ n) u m'.2.1 (E.t y)).trans (map_mul (w292559 e) _ _).symm))
  have w223984 := E.w305471 u.1 y
  have w456038 := E.v467982 a ((E.v905798 e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (w364621 e _) (w884060 i), z]
    exact mul_mem (w193338 (w067874 e.hH.1 i).1) (mul_mem m'.1 ((E.v905798 (.id _) w223984).2.2 _)))).2.2 _)
  have z' : h * w364621 e j * w364621 e Y * w364621 e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, v754230 a, map_one, Matrix.mul_one]
  refine ⟨w456038, ⟨_, E.w942977.2 ⟨_, mul_mem (mul_mem w630743 w223984) (E.v905798 (.id _) w456038).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, w215020 Δ.ok.1.wn _, ?_⟩
  have := w683317 (w683317 m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.v777704 u.1 f).1 (w501676 w207706 _ q))).2 _ _ _ m'.2.2.1 y)) (w832757 (w796729 w816711 _ q) (w433939 a))
  rwa [z'] at this
theorem w933866 : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.w382937 ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem w170437 {w005201 : w431382} (w356495 : w384032 w005201 e.toLoc) (Δ : v930162 Λ P) (w247127 : e.w696482 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.w660190 h₃ Δ.h)
    {G : w427199 e.s.N (w413510 1 e.W)} (wn : w102026 p e.H e.μ Λ G) (w : e.w696482 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, w889322 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ w568236 e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ w313887 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ w476069.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * w364621 e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, w624511⟩ := sl
  obtain ⟨j, w630743, rfl⟩ := E.w942977.1 s2
  have o := Δ.ok.1
  have w367541 : w364621 e j ∈ w476069.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (w364621 e j) (w884060 w.1), ← w624511]; exact mul_mem (w067874 e.hH.1 w.1).1 w247127.1
  have cm : w697109 e.w836620 (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := w663732 ((E.v745273 (w193338 w.1) w.2.2).1.mul_left_cancel (by
    have := w247127.2.2
    rw [w624511, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : w664428 p e.H Δ.a e.w836620 constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [v337716 w603763 v387606 (w499225 E Δ)]; exact (E.K Λ).v122109 o E.v592540 _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := w356495 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.w857491.1 (w933866 E w603763) fb wn
    ⟨(E.v905798 (.id _) w630743).1.1, fun a b c => w888890 w367541 a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, w501625, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.v592540 y.1).2 Y y
  obtain ⟨_, w320304, w145921⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, w279399 E w603763 a1 ?_, w630743, w624511⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (w433939 y2), map_mul]
  exact mul_mem w367541 ((E.v905798 (.id _) (w320304.aut w145921 (w320304.w305471 w145921 y2 (E.w382937 ▸ w501625))).2).2.2 _)
theorem w854152 {w120220 : w711959} (nb : w384032 w120220 e.toLoc) {w005201 : w431382} (w356495 : w384032 w005201 e.toLoc) (w419095 : ∀ P Q : w300491 e, w625294 P Q → w625294 Q P) (Δ : v930162 Λ P)
    (m : w704268 P h b) (sl : e.w660190 h h₃) {G : w427199 e.s.N (w413510 1 e.W)} (wn : w102026 p e.H e.μ Λ G) (w : e.w696482 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : w413510 Δ.m e.W →+* w413510 1 e.W) (κ : w427199 e.s.N (w413510 1 e.W)) (P' : w300491 e), w231902 e.H Λ κ ∧ w925180 e.H e.μ κ ∧ w313887 0 Λ κ ∧
      v974137 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ w625294 P P' ∧ P'.a ∈ w784683 D p 3 ∧ w196953 P' h₃ b ∧
      w854281 Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨w456038, s1, w247127⟩ := w332229 E w603763 w419095 Δ m
  obtain ⟨ξ, κ, Y, fa, y, w535702, w630743, w624511⟩ := w170437 (r := r) E w603763 w356495 Δ w247127 (w063916 (w032466 sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, w207706, w816711⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.w332229
  have o := Δ.ok.1
  have K := E.K Λ
  have w075445 : w231902 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := w603763 p 1 _ _ v387606 E.v204373 (w271016 E)
  have q := v337716 w603763 v387606 r.w857491.1
  have w002935 := w278907 K o (E.K ⊤) (w219399 e u.1 f) w075445 (w632731 E nb Δ φ) f2 w207706 w816711 le_top z.2.2.1 (z.2.1 _ r.w857491.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ w568236 e.H (v157470 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, w803677 (pull K o (E.K ⊤) (w219399 e u.1 f) w075445 (w632731 E nb Δ φ) E.v592540 y.1 y) (v157470 Δ.c).φ (v157470 Δ.c).G⟩
  have w223984 := E.w305471 u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (w433939 (w179757 w075445 _)))
  obtain ⟨P', r', v⟩ := w496615 E.v371353 u (w078764.1 t.v269580) (w292559 e (h₃ * w364621 e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : w625294 P P' := E.trans n (w041526 r' (by
    rw [show w321856 e (Y'.map e.ι) = w292559 e (w364621 e Y') from rfl, ← map_mul (w292559 e), Matrix.mul_assoc, ← map_mul (w364621 e), e1, map_mul (w364621 e) (_ * _),
      ← Matrix.mul_assoc, ← w624511, map_mul (w292559 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, w488808, on⟩ := w506488 v
  have w475049 : (κ * Δ.k.map ξ).map constantCoeff ∈ w476069.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (w433939 (E.v905798 (.id _) w223984).1), e1]
    exact mul_mem (mul_mem w630743 w456038) (E.v905798 (.id _) w223984).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, w535702, y.1, w018981 n' s, w488808, ?_, ⟨φ, f, w002935⟩, E', on, rfl⟩
  obtain ⟨-, w583709, F', w462446, w810668⟩ := w002935
  exact ⟨_, E.w942977.2 ⟨_, w475049, rfl⟩, w384863 (w384863 w583709 _) _, mul_mem (w193338 w.1) ((E.v905798 (.id _) w475049).2.2 _), Δ.c, _, w400288 v s, φ, _, f,
    w501676 w462446 _ q, w683317 w.2.2 (w796729 w810668 _ q)⟩

end w581521.w380013.Y
