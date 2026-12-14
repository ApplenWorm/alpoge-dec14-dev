import P.M04843

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix TrivSqZeroExt
open w692049 (w555103)
variable {n l p m : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A R : Type} [CommRing A] [CommRing R]
  {a : w151962 n m R} {x x' : R →+* A} {G G' : w427199 n A} {φ : A →+* A}

variable (m A) in
abbrev w599178 := TrivSqZeroExt A (Fin m → A)
variable (a x) in
def w564363 : R →+* w599178 m A where
  toFun f := (x f, fun j => x (a.d j f))
  map_one' := TrivSqZeroExt.ext (map_one x) (funext fun j => (congrArg x (a.d j).map_one_eq_zero).trans (map_zero x))
  map_zero' := TrivSqZeroExt.ext (map_zero x) (funext fun j => (congrArg x (map_zero (a.d j))).trans (map_zero x))
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (funext fun j => (congrArg x (map_add (a.d j) f g)).trans (map_add x _ _))
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) (funext fun j => show x (a.d j (f * g)) =
    x f * x (a.d j g) + x (a.d j f) * x g by simp [mul_comm])
def w099882 (ε : Fin m → A) (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0) : w599178 m A →+* A where
  toFun u := u.fst + ε ⬝ᵥ u.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp only [fst_add, snd_add, dotProduct_add]; ring
  map_mul' u v := by
    rw [fst_mul, snd_mul, dotProduct_add, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -s u.snd v.snd
theorem w660834 : ∃ d : w927134 (w599178 m A), ∀ u, d u = inr u.snd :=
  ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun u : w599178 m A => (inr u.snd : w599178 m A)) fun u v => inr_add _ _ _))
    fun u v => show (inr (u * v).snd : w599178 m A) = u * inr v.snd + v * inr u.snd from
      TrivSqZeroExt.ext (by simp) (by simp [snd_mul]), fun _ => rfl⟩
def w795302 : w599178 m A →+* A := (fstHom A A (Fin m → A)).toRingHom
theorem w814645 (P : w590302 p A) : w590302 p (w599178 m A) := w276370 (ι := Option (Fin m))
  { (Equiv.piOptionEquivProd (β := fun _ => A)).symm with map_add' := fun u v => funext fun i => by cases i <;> rfl } P
theorem w509671 (L' : Lift p φ) : Lift p ((algebraMap A (w599178 m A)).comp (φ.comp w795302)) := fun u => by
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (L' u.fst)
  refine Ideal.mem_span_singleton.2 ⟨inl c - inr (u.fst ^ p.pred • u.snd), TrivSqZeroExt.ext ?_ ?_⟩
  · rw [fst_sub, fst_pow, fst_mul, fst_natCast, fst_sub, fst_inl, fst_inr, sub_zero]; exact h
  · rw [snd_sub, snd_pow, ← nsmul_eq_mul, snd_smul, snd_sub, snd_inl, snd_inr, zero_sub, smul_neg]; exact zero_sub _
theorem w523731 (fb : w833885 p H μ Λ a) (P : w590302 p A) (L' : Lift p φ) {ε : Fin m → A} (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0)
    (w870515 : (w099882 ε s).comp (w564363 a x) = x') (t : ∀ j, x' (a.t j) - x (a.t j) = ε j) (z : ∀ i, φ (ε i) = 0) (b : w664428 p H a φ x G)
    (b' : w664428 p H a φ x' G') : G' = G - G * ad H.L A (∑ j, ε j • fun c => x (a.A j c)) := by
  obtain ⟨⟨M, c, -⟩, k⟩ := fb _ _ (w564363 a x) (w814645 P) (w509671 L')
  obtain ⟨d, hd⟩ := w660834 (m := m) (A := A)
  obtain rfl : M.map w795302 = G := (fb A φ x P L').1.unique (w529939 c w795302 rfl) b
  obtain rfl : M.map (w099882 ε s) = G' := (fb A φ x' P L').1.unique (w870515 ▸ w529939 c (w099882 ε s) (RingHom.ext fun u =>
    show φ (u.fst + ε ⬝ᵥ u.snd) = φ u.fst + ε ⬝ᵥ 0 by simp [dotProduct, z])) b'
  have w895075 : ∀ u, w099882 ε s (d u) = w099882 ε s u - w795302 u := fun u => (congrArg _ (hd u)).trans
    (show 0 + ε ⬝ᵥ u.snd = u.fst + ε ⬝ᵥ u.snd - u.fst by ring)
  have w : ∀ (j : Fin m) u, ε j * w099882 ε s u = ε j * w795302 u := fun j u => by
    have := s (Pi.single j 1) u.snd
    rw [dotProduct_single_one] at this
    exact (mul_add _ _ _).trans ((congrArg _ this).trans (add_zero _))
  have fl := ((k M c).2.1 d).trans ((congrArg (ad H.L _ · * M) (Finset.sum_eq_zero fun j _ =>
    (congrArg (· • _) ((hd _).trans (inr_zero _))).trans (zero_smul _ _))).trans (by rw [L.w611040, zero_mul]))
  replace t : ∀ j, w099882 ε s (d (w564363 a x (a.t j))) = ε j := fun j =>
    (w895075 _).trans ((congrArg (· - _) (DFunLike.congr_fun w870515 _)).trans (t j))
  have w943003 : ∀ f, x f = w795302 (w564363 a x f) := fun _ => rfl
  clear k c b b' w870515 hd fb
  ext i j
  have := congrArg (w099882 ε s) (congrFun₂ fl i j)
  rw [Matrix.add_apply, map_add, map_apply, w895075, L.w963047, Finset.mul_sum, Matrix.sum_apply, map_sum] at this
  rw [L.w963047, Finset.mul_sum, Matrix.sub_apply, Matrix.sum_apply, eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)) (this.trans (map_zero _))
  rw [L.w758509, L.w758509, mul_smul_comm, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, t, w,
    show (fun c => x (a.A q c)) = w795302 ∘ fun c => w564363 a x (a.A q c) from rfl, w600122, ← Matrix.map_mul, map_apply]
theorem v910903 (o : a.v364617 p H μ Λ) (fb : w833885 p H μ Λ a) (P : w590302 p A) (L' : Lift p φ)
    (sq : ∀ f g, (x' f - x f) * (x' g - x g) = 0) (z : ∀ i, φ (x' (a.t i) - x (a.t i)) = 0) (b : w664428 p H a φ x G)
    (b' : w664428 p H a φ x' G') : G' = G - G * ad H.L A (∑ j, (x' (a.t j) - x (a.t j)) • fun c => x (a.A j c)) := by
  have := P.2
  have ch := w581521.w568236.w862183.v113546 o.w368920 (Ideal.mem_span_singleton_self (p : A)) (x := x) (δ := x'.toAddMonoidHom - x.toAddMonoidHom)
    (fun f g => show x' (f * g) - x (f * g) = x f * (x' g - x g) + x g * (x' f - x f) by
      rw [map_mul, map_mul]; linear_combination sq f g) o.dt
  exact w523731 fb P L' (fun v w => (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [mul_mul_mul_comm, sq, zero_mul])) (RingHom.ext fun f => (congrArg (x f + ·) (ch f).symm).trans (add_sub_cancel _ _))
    (fun _ => rfl) z b b'

end w581521.w380013.w559729
