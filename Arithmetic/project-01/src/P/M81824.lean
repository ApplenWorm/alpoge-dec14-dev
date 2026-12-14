import P.M99403

set_option autoImplicit false
noncomputable section
namespace w258468.w301416
open MvPolynomial Set w341306.w618655
open Filter hiding map

variable {α K Ω : Type} [Field K] [Field Ω] {l : Filter α} {ψ : α → K → Ω}

variable (l ψ) in
structure w119390 : Prop where
  int : ∀ n : ℤ, ∀ᶠ a in l, ψ a n = n
  add : ∀ x y, ∀ᶠ a in l, ψ a (x + y) = ψ a x + ψ a y
  mul : ∀ x y, ∀ᶠ a in l, ψ a (x * y) = ψ a x * ψ a y

theorem w529218 [CharZero K] [CharZero Ω] (h : ∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) :
    ∃ ψ : Finset K → K → Ω, w119390 atTop ψ := by
  classical
  have m (x : K) : ∀ᶠ S : Finset K in atTop, x ∈ Algebra.adjoin ℚ (S : Set K) :=
    (eventually_ge_atTop {x}).mono fun _ p => Algebra.subset_adjoin (p (Finset.mem_singleton_self x))
  refine ⟨fun S x => if p : x ∈ Algebra.adjoin ℚ (S : Set K) then (h S).some ⟨x, p⟩ else 0, fun n => .of_forall fun S => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [dif_pos (intCast_mem _ n)]
    exact map_intCast (h S).some n
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (add_mem p q), ← map_add]
    rfl
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (mul_mem p q), ← map_mul]
    rfl

theorem w423306 {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    aeval (fun p : n × n => M p.1 p.2) (Matrix.mvPolynomialX n n ℤ).det = M.det := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]

theorem w169283 (ι : Type) [Fintype ι] (b : ℕ) : {P : MvPolynomial ι ℤ | w689164 b P}.Finite :=
  ((Finite.pi' fun _ : Fin b → Option ι => finite_Icc (-b : ℤ) b).image v116123).subset fun _ ⟨a, p, e⟩ =>
    ⟨a, fun w => by have := p w; constructor <;> omega, e.symm⟩

namespace w119390
variable (h : w119390 l ψ) {ι κ : Type}
include h

theorem v665726 : ∀ᶠ a in l, ψ a 0 = 0 := by simpa using h.int 0
theorem v122109 : ∀ᶠ a in l, ψ a 1 = 1 := by simpa using h.int 1

theorem w455305 (y : ι → K) (P : MvPolynomial ι ℤ) : ∀ᶠ a in l, ψ a (aeval y P) = aeval (fun i => ψ a (y i)) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using h.int n
  | add p q hp hq => filter_upwards [hp, hq, h.add (aeval y p) (aeval y q)] with a s t u using by rw [map_add, map_add, u, s, t]
  | mul_X p i hp => filter_upwards [hp, h.mul (aeval y p) (y i)] with a s u using by rw [map_mul, map_mul, aeval_X, aeval_X, u, s]

theorem v164908 {x : K} (n : x ≠ 0) : ∀ᶠ a in l, ψ a x ≠ 0 := by
  filter_upwards [h.v122109, h.mul x x⁻¹] with a s t using left_ne_zero_of_mul_eq_one (by rw [← t, mul_inv_cancel₀ n, s])

theorem v308409 (x : K) : ∀ᶠ a in l, ψ a x⁻¹ = (ψ a x)⁻¹ := by
  by_cases n : x = 0
  · exact h.v665726.mono fun a s => by rw [n, inv_zero, s, inv_zero]
  · filter_upwards [h.v122109, h.mul x x⁻¹] with a s t using eq_inv_of_mul_eq_one_right (by rw [← t, mul_inv_cancel₀ n, s])

theorem v964276 (x y : K) : ∀ᶠ a in l, ψ a (x / y) = ψ a x / ψ a y := by
  filter_upwards [h.v308409 y, h.mul x y⁻¹] with a s t using by rw [div_eq_mul_inv, div_eq_mul_inv, t, s]

theorem pow (x : K) (n : ℕ) : ∀ᶠ a in l, ψ a (x ^ n) = ψ a x ^ n := by simpa using h.w455305 (fun _ : Unit => x) (X () ^ n)

theorem v511422 {p : ℕ} (u : Fin p → K) (v : Fin p → Fin p → K) :
    ∀ᶠ a in l, ψ a (v511422 u v) = v511422 (fun i => ψ a (u i)) fun i j => ψ a (v i j) := by
  filter_upwards [h.w455305 (fun s : Fin p × Fin p => v s.1 s.2 / u s.2) (Matrix.mvPolynomialX _ _ ℤ).det,
    eventually_all.2 fun s : Fin p × Fin p => h.v964276 (v s.1 s.2) (u s.2)] with a s t
  rw [funext t] at s
  exact (congrArg _ (w423306 _).symm).trans (s.trans (w423306 (Matrix.of fun i j => ψ a (v i j) / ψ a (u j))))

theorem w641148 {p : ℕ} (s : K) (τ u : Fin p → K) (ξ : K) (k) :
    ∀ᶠ a in l, ψ a (w641148 s τ u ξ k) = w641148 (ψ a s) (fun i => ψ a (τ i)) (fun i => ψ a (u i)) (ψ a ξ) k := by
  rcases k with (_ | i) | _ | i | i
  · exact .of_forall fun a => (congrArg _ (div_one s)).trans (div_one _).symm
  exacts [h.v964276 _ _, h.v308409 _, .of_forall fun _ => rfl, h.v308409 _]

variable [Fintype ι] {b : ℕ} {y : ι → K}

theorem v456095 (f : v810589 b y) : ∀ᶠ a in l, v810589 b fun i => ψ a (y i) := by
  refine (eventually_all_finite (w169283 ι b)).2 fun P w => ?_
  by_cases z : P = 0
  · exact .of_forall fun _ _ => z
  · filter_upwards [h.v164908 (mt (f P w) z), h.w455305 y P] with a s t u using (s (t.trans u)).elim

theorem v485831 {u : K} {v : ι → K} (r : v375591 b y u v) : ∀ᶠ a in l, v375591 b (fun i => ψ a (y i)) (ψ a u) fun i => ψ a (v i) := by
  obtain ⟨R, w, r1, r2, w080042⟩ := r
  have e (Q : MvPolynomial (Option ι) ℤ) : ∀ᶠ a in l, ψ a (aeval (fun o : Option ι => o.elim u y) Q) =
      aeval (fun o : Option ι => o.elim (ψ a u) fun i => ψ a (y i)) Q :=
    (h.w455305 _ Q).mono fun a s => s.trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
  filter_upwards [e R, eventually_all.2 fun o => e (pderiv o R), h.v665726, h.v164908 r2,
    eventually_all.2 fun i => (h.add (aeval (fun o : Option ι => o.elim u y) (pderiv (some i) R))
      (v i * aeval (fun o : Option ι => o.elim u y) (pderiv none R))).and (h.mul (v i) (aeval (fun o : Option ι => o.elim u y) (pderiv none R)))]
    with a s t z n q
  exact ⟨R, w, by rw [← s, r1, z], t none ▸ n, fun i => by rw [← t, ← t, ← (q i).2, ← (q i).1, w080042, z]⟩

theorem w511153 [Finite κ] {c : ℕ} {g g' : Fin c → κ → K} (r : w310941 b y g g') :
    ∀ᶠ a in l, w310941 b (fun i => ψ a (y i)) (fun j k => ψ a (g j k)) fun j k => ψ a (g' j k) := by
  refine eventually_all.2 fun k => ?_
  obtain ⟨N, n1, w570428, Q, q, e⟩ := r k
  choose P w hP using q
  filter_upwards [eventually_all.2 fun j => h.w455305 (Sum.elim y (Sum.elim (fun j => g j (k j)) fun j => g' j (k j))) (P j), h.int N,
    h.w455305 (Sum.elim (fun j => g j (k j)) Q) (∑ j, X (.inl j) * X (.inr j))] with a s t u
  refine ⟨N, n1, w570428, fun j => ψ a (Q j), fun j => ⟨P j, w j, ?_⟩, ?_⟩
  · beta_reduce
    rw [← hP, s]
    exact congrArg (aeval · (P j)) (funext fun o => by rcases o with _ | _ | _ <;> rfl)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Int.cast_natCast] at t u
    rw [← t, ← u, e]
end w119390

end w258468.w301416
