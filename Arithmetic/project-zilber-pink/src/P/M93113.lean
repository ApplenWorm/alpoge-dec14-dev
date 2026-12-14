import P.M03519
import P.M00576
import P.M86032

set_option autoImplicit false
noncomputable section
namespace w581521.w323815.N
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750
open w933418 (v921748 w289150 w940399 v159054 v083616 Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def w962158 : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem w962158.v807956 (h : w962158 p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : w962158 p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : w962158 p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem w962158.v375454 (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem w962158.eq (c : w590302 p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (v750018 c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.v375454 r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def w236842 {Q} (h : w280016 Q) (s : w681938) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem w733121 {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : w280016 Q) {s : w681938} {p : ℕ} [Fact p.Prime] (l : w236842 h s < p) : Q p s.H s.μ ⊤ (w236842 h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (w990750.w569586 s)

structure v568754 {D : w063846} (C : D.v410370) (p : ℕ) [Fact p.Prime] extends w681938 where
  v : v921748 p
  c : w295602 D.n ℝ
  𝔱 : w508236 D.n
  δ : w427199 D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (w933418.w132440 C s K₁ N)
  𝒜 : ∀ M, Set (w289150 v C s M)
  F : w933418.w023148 v C s H 𝒜 𝒢 r m c 𝔱
  w073250 : r.Coprime p
  w883369 : w933418.v265048 v C r m c 𝔱 δ
  pad : w590302 p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  w007366 : v.w612089 σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : w289150 v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  w060248 : a₀ ∈ 𝒜 3 ∧ a₀.w662836 x₀ c E₀
  G₀ : w427199 s.N v.V
  K : w613442 p H μ ⊤
  w225675 : w568236.w820100
  mor : w568236.w880304
  can : w568236.w809085
  lt : w236842 w568236.v795964 tow681938 < p ∧ w236842 mor tow681938 < p ∧ w236842 can tow681938 < p
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : v568754 C p} {M M' d d' : ℕ} {a : w289150 e.v C e.s M} {b : w289150 e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : w427199 D.n ℚ} {x : a.R →+* e.v.V} {k : w427199 e.s.N e.v.V} {y : w295602 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : w427199 e.s.N a.R}
variable (e) in
abbrev w321856 : w427199 e.s.N e.v.V →+* w427199 e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem w618912 : Function.Injective (w321856 e) := Matrix.map_injective Subtype.val_injective
theorem v885041 {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem w951349 : ¬ IsUnit (p : e.v.V) := v885041.2 e.v.lt
variable (a φ G) in
def v157470 : w151962 e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem w510753 (m : a ∈ e.𝒜 M) : w568236.w682062 p a.t := ⟨⟨a.w589363, a.w619158⟩, (e.F.dom M a m).1, a.w368920⟩
theorem w844389 (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.w225675 p _ _ _ Fact.out (w510753 m)).1
theorem w254398 (m : a ∈ e.𝒜 M) : w568236.w636364 p e.H ⊤ (v157470 a φ G) :=
  ⟨⟨a.w589363, a.w619158⟩, (e.w225675 p _ _ _ Fact.out (w510753 m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.w642268⟩
theorem w076561 : w568236.w881715 e.H e.μ ⊤ (v157470 a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.w076561⟩
theorem w461420 (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : w102026 p e.H e.μ ⊤ G)
    (f : ∀ i, w373940 e.H (v157470 a φ G) (v157470 a φ G) (a.d i) (.id _) φ G) : (v157470 a φ G).v364617 p e.H e.μ ⊤ :=
  have o := w254398 (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, w076561, fun i => by simpa [w373940, v157470, a.dt] using f i, w⟩
theorem w142278 {R : Type} [CommRing R] {G : w427199 e.s.N R} : w933418.w925180 G ↔ w925180 e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem w376899 (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = w237790 p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem w166225 (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.w499190 M a m; ⟨k, h⟩
theorem v584265 (m : a ∈ e.𝒜 M) (h : a.w662836 x y E) (h' : a.w662836 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((w257436.1
    (((e.w883369.w719260 (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (w925025 (w238020 h))).2 γ (w912113 (w166225 m) g)
      (u ▸ w925025 (w238020 h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem w628036 (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.w662836 x y E) :
    ∃ E', b.w662836 (x.comp η) (v159054 α y) E' ∧ E' * v083616 α = w321856 e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [v584265 m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem w118672 (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.w662836 x y E) : b.w662836 (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := w628036 m o h
  rw [w501138, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [w221738, w] at u
theorem w093127 (o : Over a b η g α) : w231902 e.H ⊤ g.1 ∧ w925180 e.H e.μ g.1 ∧
    ∀ i, w373940 e.H (v157470 a (.id _) 0) (v157470 b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, w142278.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def w930534 (α : w427199 D.n ℚ) (k : w427199 e.s.N e.v.V) : Prop := ∃ E, a.w662836 x (v159054 α e.c) E ∧ E * v083616 α = w321856 e k * e.E₀
variable (a x k) in
def v522024 : Prop := ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ w930534 a x α k
theorem w751525 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.w662836 x (v159054 α e.c) E) :
    w930534 a x α k ↔ w930534 b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := w628036 m o h
  rw [← w354353] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [w728465, ← Matrix.mul_assoc, w, v584265 m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [v584265 m' t u, w728465, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (w321856 e)).exists_left_inv
    have q : z * w321856 e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem v522024.map (h : v522024 a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : w940399 D D d β) (o : Over a b η g β) :
    v522024 b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', w138600 u u', (w751525 m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def v601406 (P : ∀ {M} (a : w289150 e.v C e.s M), (a.R →+* e.v.V) → w427199 e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → w940399 D D d α → Over a b η g α → ∀ x k, v522024 a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : w289150 e.v C e.s M), (a.R →+* e.v.V) → w427199 e.s.N e.v.V → Prop}
theorem v791119 (i : v601406 e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : w940399 D D d β) (o : Over a b η g β)
    (u' : w940399 D D d α) (h : a.w662836 x (v159054 α e.c) E) :
    (∃ k, w930534 a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, w930534 b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (w751525 m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (w751525 m m' o h).2 s, (t _ ((w751525 m m' o h).2 s)).trans q⟩
theorem w536462 (i : v601406 e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : w940399 D D d α) (h : a.w662836 x (v159054 α e.c) E) :
    ∃ k, w930534 a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, w841755, j, s⟩ := e.F.w499190 M a m
  have X := (w238020 e.w060248.2).choose_spec.1
  have u1 : w940399 D D d 1 := w089934 u.1
  have w737203 := (w221738 e.c).symm ▸ e.w060248.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.w548916 1 d α e.c b w841755 _ _ (Nat.coprime_one_left p) c u X (w118672 m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.w548916 1 d 1 e.c e.a₀ e.w060248.1 _ _ (Nat.coprime_one_left p) c u1 X w737203
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, w165681⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← w221738 e.c] at o₁ o₂ w165681
  rw [v791119 i m w841755 c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← v791119 i m₁ w841755 c u v₁ u1 o₁, ← mul_one (1 : w427199 D.n ℚ),
    ← v791119 i m₃ m₁ c u1 w₁ u1 w165681, v791119 i m₃ m₂ c u1 w₂ u1 w165681, mul_one (1 : w427199 D.n ℚ), v791119 i m₂ e.w060248.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, w737203, by rw [w501138, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem w670196 (i : v601406 e P) (m : a ∈ e.𝒜 M) (h : v522024 a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := w536462 i m c u t
  rwa [w618912 (w458016 e.w060248.2 (s.symm.trans (v584265 m t t' ▸ s')))]
theorem w787023 (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : w940399 D D d α) (h : a.w662836 x (v159054 α e.c) E) : ∃ k, w930534 a x α k :=
  (w536462 (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem v522024.v905798 (h : v522024 a x k) (m : a ∈ e.𝒜 M) : w231902 e.H ⊤ k ∧ w925180 e.H e.μ k :=
  (w670196 (P := fun _ _ k => w231902 e.H ⊤ k ∧ w925180 e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := w179757 (w093127 o).1 x
    have f := w384863 (w093127 o).2.1 x
    refine ⟨fun t => ⟨w939312 u t.1, w318516 f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (w433939 u)]
    exact ⟨w939312 (w860305 u) t.1, w318516 (v165967 f (w433939 u)) t.2⟩) m h).2 ⟨w835229, w906533⟩
theorem w075266 (h : y ∈ D.X) (c) : y ∈ D.v460018 ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [w729349, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : w962158 p {x | ∃ k, v522024 a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.w499190 M a m
  obtain ⟨b, w841755, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b w841755).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.w561042 M c a m ⊤ (.inl rfl) _ y (w075266 (w238020 o).choose_spec.1 _) E 1 1 (fun _ => f)
    (w118672 w841755 l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (w787023 m (e.w073250.pow_left j) u o').imp fun _ s => ⟨_, _, e.w073250.pow_left j, u, s⟩, by simpa using t⟩

end w581521.w323815.N
