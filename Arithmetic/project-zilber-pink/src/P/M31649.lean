import P.M11612
import P.M98117

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w443636
open Matrix w380013 w380013.w559729 IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open w692049 (w555103)
open Lie (v298013)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : w798693 p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def w929671 (f : U.S) : Prop := ∀ z ∈ U.w380327, z ∈ 𝒪 → (p : W) ∣ z f
def w056596 (z : U.S →+* W) : Prop := ∀ f, w929671 U 𝒪 f → (p : W) ∣ z f
def w449706 (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, w929671 U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem v780494 (q : (w584435 p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem w056596.ex (c : w056596 U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.w380327, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem w056596.v551651 (c : w056596 U 𝒪 z) : w449706 U 𝒪' z → ∃ y ∈ U.w380327, y ∈ 𝒪 ∧ w449706 U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : w371044 p W)
include w
theorem w449706.v510590 : w449706 U 𝒪 z → w056596 U 𝒪 z := fun ⟨_, a, b⟩ f v => v780494 w.2.2.1.isPrime (map_mul z _ f ▸ w669836 z (b f v)) a
variable (w410163 : w842124)
include w410163
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := w410163 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ w584435 p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem w056596.v341924 (c : w056596 U 𝒪' z) (k : ∀ y ∈ U.w380327, y ∈ 𝒪' → w449706 U 𝒪 y) : w449706 U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w w410163 z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (v780494 w.2.2.1.isPrime (map_mul y ε h ▸ w669836 y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.w962158 {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, w449706 U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w w410163 z
  by_contra n
  choose f v u using fun i => show ∃ f, w929671 U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (w430807 : w703814) {π : U.S →+* V.S} (a : w954675 U V π) {y : V.S →+* W}
include w430807 a
theorem pull : w449706 U 𝒪 (y.comp π) → w449706 V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((w430807 p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (w410163 p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (v780494 w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact w669836 z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.w806956) {𝒬} (k : ∀ z ∈ V.w380327, z ∈ 𝒬 → z.comp π ∈ 𝒪) : w449706 V 𝒬 y → w449706 U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w w410163 (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((w430807 p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (v780494 d (map_mul π ε f ▸ w669836 π ((e f).1 t)) (mt (w669836 y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (v780494 d (c (π f) fun z s o => v _ ((a.w403562 z).trans s) (k z s o)) (mt (w669836 y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : w760503) (eps : w015664) [IsLocalRing A] (P : w590302 p A)
include P
theorem pm : w584435 p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem v584265 (hp : p.Prime) {η : R →+* S} (c : w590302 p S) (t : w377851 p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, w085426, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (w584435 p A) x (w581521.w568236.v011502 x)
  let ρ : A ⧸ w584435 p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [w085426, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem w277735 (w : w371044 p W) (w410163 : w842124) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.w380327, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, w838305⟩ := (w410163 p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have w862646 : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (w584435 p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, w862646, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 w838305 (f - U.j a)
  obtain ⟨z, ⟨w617143, w020316⟩, -⟩ := el p _ _ W _ w.1 U.pad U.w368920 _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [w862646]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun w020316 (.C a), v584265 el eps P w.1 U.pad U.w368920 ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun w617143 f).symm)⟩
  rw [RingHom.comp_assoc, w020316]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (w584435 p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (w584435 p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (w584435 p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : w427199 n A} {φ : A →+* A}
theorem w538806 : w686899 p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem w630387 (h : g = g') : w686899 p k g g' := w538806.2 (congrArg _ h)
theorem w839970 (h : w686899 p k g g') : w686899 p k g' g := w538806.2 (w538806.1 h).symm
theorem w861308 (h : w686899 p k g g') (h' : w686899 p k g' g'') : w686899 p k g g'' := w538806.2 ((w538806.1 h).trans (w538806.1 h'))
theorem w914631 (f) (h : w686899 p k g g') : w686899 p k (f * g) (f * g') := w538806.2 (by rw [map_mul, map_mul, w538806.1 h])
theorem w655783 (f) (h : w686899 p k g g') : w686899 p k (g * f) (g' * f) := w538806.2 (by rw [map_mul, map_mul, w538806.1 h])
theorem w745825 (z : A →+* B) (h : w686899 p k g g') : w686899 p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((w754871 z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem w174216 (a : w231902 H (w476069.w095070 ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem w283867 (a : w231902 H (w476069.w095070 ⊤ μ) g) : w925180 H μ g := fun _ _ h => by_contra fun z => h.ne (w174216 a z)
theorem w818254 (a : w231902 H (w476069.w095070 ⊤ μ) g) : w237790 p H μ A * g = g * w237790 p H μ A := Matrix.ext fun i j => by
  rw [w237790, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [w174216 a z, mul_comm]
theorem w320052 : w565168 p H μ k G → w925180 H μ G := fun ⟨_, a, _, e⟩ => e ▸ w318516 (w885129 _) (w283867 a)
theorem w621459 : w565168 p H μ k (w237790 p H μ A) := ⟨1, w835229, w630387 rfl, (mul_one _).symm⟩
theorem w414433 (z : A →+* B) : w565168 p H μ k G → w565168 p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, w179757 a z, w861308 (w745825 z c) (w630387 (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, w449680]⟩
theorem w411535 (a : w231902 H (w476069.w095070 ⊤ μ) g) : w565168 p H μ k G → w565168 p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, w939312 (w939312 a b) (w860305 a), w861308 (w655783 _ (w914631 _ c)) (w630387 (by rw [mul_one, mul_nonsing_inv _ (w433939 a)])), by
    simp only [e, ← mul_assoc, w818254 a]⟩
theorem w169585 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : w925180 H μ f) : f * w237790 p H μ A = w237790 p H μ A * v156606 p H μ f := Matrix.ext fun i j => by
  rw [w237790, mul_diagonal, diagonal_mul, v156606, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def w622489 (A : Type) [CommRing A] (x : w427199 n (ZMod (p ^ k))) : w427199 n A := x.map fun c => ((c.cast : ℤ) : A)
theorem w384788 (z : A →+* B) (x : w427199 n (ZMod (p ^ k))) : (w622489 A x).map z = w622489 B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : w590302 p A) (w384715 : Lift p φ)
include hp P w384715
theorem w609940 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (w584435 p A).IsPrime) (s : w565168 p H μ k G) (s' : w565168 p H μ k G') (a : w925180 H μ f)
    (c : w697109 φ G G' f) : ∃ x : w427199 n (ZMod (p ^ k)), w686899 p k f (w622489 A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [w697109, ← mul_assoc, w169585 w (w384863 a φ), mul_assoc, mul_assoc] at c
  have := w861308 (w861308 (w839970 (w655783 f v1)) (w630387 (w771491 P.1 c))) (w914631 _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q w384715 _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : w151962 n m R} (ok : a.v364617 p H μ ⊤) {σ : W →+* W}
include o ok
omit w384715
theorem w876648 {x} : w664428 p H a φ x G → w664428 p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((w581521.w568236.w254398 ok).w649965 hp (w581521.w568236.w206300 hp o P) t.1).unique t t']
theorem w262128 {x} (h : w664428 p H a φ x G) (u : IsUnit (w644965 H μ G)) : IsUnit (w644965 H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : w686899 p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((w581521.w568236.w254398 ok).w609755 hp (w581521.w568236.w206300 hp o P) t.1 t).2 i j)
  refine w324479 P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← w303627, ← w303627]
  exact congrArg _ (w538806.1 (w861308 (w630387 (one_mul _).symm) (w655783 _ (w839970 c))))
theorem w993498 (I : w387077 p H μ σ k a U) {z : U.S →+* A} (h : w664428 p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    w697109 φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  w876648 hp P o ok (w529939 b e) h ▸ w957214 c e

end w581521.w556393.w443636
