import P.M00576
import P.M52827
import P.M05561

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 IsLocalRing
open w692049 (w555103)
section
variable {n l : ℕ} {H : w555103 n l}
variable (H) in
structure w239167 (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : w427199 n R}, IsUnit (c.factorial : R) → g ∈ w476069.G H Λ ⊤ → w231902 H Λ g ∧ g⁻¹ ∈ w476069.G H Λ ⊤
  w305471 : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : w427199 n R}, IsUnit (c.factorial : R) → w231902 H Λ g →
    w476069.w095252 (maximalIdeal R) g 1 → g ∈ w476069.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : w427199 n R},
    IsUnit (c.factorial : R) → w231902 H ⊤ g → g.map τ ∈ w476069.G H ⊤ ⊤ → g ∈ w476069.G H ⊤ ⊤
theorem w320304 (w109143 : w476069.w781405) (σ : w476069.Std H) : ∃ c, w239167 H c := by
  obtain ⟨c, -, h⟩ := σ.w858857
  obtain ⟨c', -, h'⟩ := w109143 n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have w338389 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → w476069.v364617 c' (⊤ : Subring R) := fun u =>
    (w338389 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : w427199 n R}, IsUnit ((c + c').factorial : R) → g ∈ w476069.G H Λ ⊤ →
      w231902 H Λ g ∧ g⁻¹ ∈ w476069.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.w667625 m, fun i j z => by_contra fun k => z (w476069.v011509.w433694 m i j k)⟩,
    ((h _ u).1.w086024 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (w433939 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((w860305 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (w179757 a τ).1
  rw [w476069.w749008 (h _ u').1.two] at q'
  rw [w476069.w749008 t] at q
  obtain ⟨δ, ⟨d1, k, w456038, w475049⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', w303567, w824431⟩, -⟩ := (q 1).1 (w835229 (Λ := ⊤)).1
  have mp : ∀ {δ : w427199 n ℤ} {g k : w427199 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, w476069.w558780 τ t w456038, mp w475049⟩ ⟨d2, _, mul_mem (w476069.w558780 τ t w303567) m, by
    rw [← mul_assoc, ← mp w824431, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from w766342 (w338389 u).isRegular (by
    rw [w475049, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, w824431, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 (a1 u w303567).1)])]
  exact mul_mem (a1 u w303567).2 w456038
theorem w459257 {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : w590302 p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (w424399 h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : w476069.v574918 e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : w151962 e.s.N m R} {b : w151962 e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : w427199 e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : w427199 e.s.N R}
theorem v863990 (s : e.w.V) : e.v.ν s ≤ 1 := (e.w285451 _).1 s.2
theorem v456779 : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (v863990 u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.w285451 _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem v447657 (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, v456779]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem w382937 {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, v456779.2 (h none), fun i => v456779.2 (h (some i))⟩
include e in
theorem v527400 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem v176317 : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem v918797 : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def w943200 (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem w943200.v269580 (h : w943200 e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (v527400 (e := e))).not_ge (one_le_pow₀ u)
theorem w820050 (h3 : 3 < p) : w943200 e p := by
  rw [w943200, v176317]
  exact pow_lt_self_of_lt_one₀ (by positivity) (v527400 (e := e)) (by omega)
variable (e) in
def w598796 (π : e.w.V) (I : Ideal e.w.V) : Prop := w943200 e π ∧ w544874 p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : w427199 e.s.N e.w.V) : Prop := ∃ π, w943200 e π ∧ w568236 e.H a (Ideal.span {π}) x x' Y
theorem w598796.w807418 (h : w598796 e π I) (m : v974137 (Ideal.span {π}) x x') (y : w568236 e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, w076212 y m h.2.2.choose_spec⟩
theorem w598796.up (h : w598796 e π I) (d : π ∣ s) (y : w568236 e.H a (Ideal.span {s}) x x' Y) : v974137 (Ideal.span {π}) x x' ∧ w568236 e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), w076212 y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem v864520 (h : e.v.ν π < 1) (m : v974137 (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (v456779.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.v269580 (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => v864520 k.1.v269580 k.2.1 f
variable (e a b η Γ) in
def w027302 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', w544874 p I π → v974137 (Ideal.span {π}) x x' → w568236 e.H a I x x' Y →
  w568236 e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def w650785 : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, w544874 p I π → v974137 (Ideal.span {π}) (x.comp η) y →
  ∃ x', v974137 (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : w590302 p e.w.V)
include v
theorem w619158 (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  w971575 v.2 (Ideal.span_singleton_le_span_singleton.2 d) (v447657 h v918797).choose_spec
theorem v498200 (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, w943200 e (f i)) :
    ∃ π I, w598796 e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := w382937 p f
  have w942729 : w943200 e π := c.elim (· ▸ w820050 h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero v918797 d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.w285451 l).2 (not_lt.1 fun u => (l1.trans_lt (v527400 (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have w079641 : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (w942729.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := v456779.2 w079641.le
  have w247127 : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt w079641).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have w187560 := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨w942729, w667433 e.v.hp.1 v.1 (.of_ne_zero z) (w619158 v w247127 w187560) (Ideal.mem_span_singleton.2 w187560)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, v447657 w247127 z⟩, c, d'⟩
variable (K : w613442 p e.H e.μ Λ)
include K
theorem T.w086941 {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, w598796 e π I ∧
    (v974137 (Ideal.span {π}) x x' ∧ w568236 e.H a I x x' Y) ∧ v974137 (Ideal.span {π}) y y' ∧ w568236 e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := v498200 v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.v105279 (o : b.v364617 p e.H e.μ Λ) (N : w027302 e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.w086941 v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.w807418 (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.v364617 p e.H e.μ Λ)
include o
theorem T.up (N : w027302 e a b η Γ) (U : w650785 p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.w086941 v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (w988352 m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (w988352 m')).1
  exact ⟨x', Y, rfl, u.w807418 (w988352 m') y, N _ I π _ _ Y Y' u.2.1 (w988352 m') y y'⟩
theorem T.v419109 (x : R →+* e.w.V) : T e a x x 1 := ⟨p, w820050 K.hp.2, K.v122109 o (w612098 K.hp.1 K.hp.2 v) x⟩
theorem T.v905798 (h : T e a x x' Y) : w231902 e.H Λ Y ∧ w476069.w095252 (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.w086941 v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.v269580.2 ((v456779.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.v269580))⟩
theorem T.v584265 (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.w086941 v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.w086941 v K k
  u.w807418 (w141780 m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.w086941 v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (w988352 m)).1
  have z := u.w807418 (w988352 m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).v584265 v K o (.v419109 v K o x))]
theorem T.w199536 (h : T e a x x' Y) (f : w925180 e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.w086941 v K h
  obtain rfl := K.w199536 o u.2.1 m y f
  exact ⟨rfl, h.v584265 v K o (.v419109 v K o x)⟩
theorem T.w656176 (x : R →+* e.w.V) {Z : w295602 e.s.N ℂ} (z : w135607 e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, w598796 e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ v974137 (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      w925180 e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := v498200 v K.hp.2 (f := fun i => ⟨Z i, (e.w285451 _).2 (not_lt.1 fun u =>
    ((h i).trans (v527400 (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.w656176 _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := w384863 f e.w.V.subtype
  rw [Matrix.map_mul, (K.w113447 _ _ v.2 (Ideal.mem_span_singleton_self _)).w477719] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.w807418 m y, this⟩
theorem inj {b : w151962 e.s.N m R'} (o' : b.v364617 p e.H e.μ Λ) (U : w650785 p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : v974137 (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, w513829⟩ : ∃ J : w427199 m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : w427199 m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨w223984, y2⟩, -⟩ := o'.w368920 _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : w427199 m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (w612098 K.hp.1 K.hp.2 v) w223984
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := w590779 o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left v918797).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← w513829, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ w424399 v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := w382937 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.w368920 _ _ (w619158 v h d) m' x (fun i => x (a.t i)) fun i => w233179 x _).unique ⟨w233179 x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := w590779 o m' c (v447657 h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, w513829] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := v456779.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ v864520 h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end w581521.w380013.w990750
