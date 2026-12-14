import P.M64320
import P.M26085
import P.M32523

set_option autoImplicit false
noncomputable section
namespace w399838.w891328.w695462
open w581521 w581521.w063846 MvPolynomial
open w964983 (v276258 v930430)
open w964983.P (w733844 w893910 w963817 w099627 w350410 w902096 w473002)
open v568754 (w403676)
variable {D : w063846} {M N w : ℕ} {Γ : Subgroup (w473129 D.n)} {α β γ δ : w473129 D.n} {μ : Type} {u : w295602 D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem v804236 {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, w228282.w145791 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem w606434 {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem w873907 (cn : w964983.w731612) (a : w323984 D.L D.y₀ β) (h : w737117 D w u α o q) (h' : w737117 D w u β q q') : w737117 D w u (α * β) o q' := fun y m => by
  rw [w963817, h _ (w893910 a m), h' y m, w099627, (w733844 cn a m).2.1, smul_smul, mul_pow]

theorem w345414 (cn : w964983.w731612) (a : w323984 D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : w737117 D w u β o q) (h' : w737117 D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (w733844 cn a w350410).1) ((h _ w350410).symm.trans (h' _ w350410)))

theorem w764666 (cn : w964983.w731612) {φ : w295602 D.n ℝ → ℂ} (l : w403676 D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : w323984 D.L D.y₀ α)
    (b : w323984 D.L D.y₀ β) (c : w323984 D.L D.y₀ γ) {y : w295602 D.n ℝ} (m : y ∈ D.X) :
    v276258 D α w φ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w * v276258 D β w φ y := by
  have j := (w733844 cn b m).2.1 (v930430 D δ)
  have a0 := (w733844 cn a (w893910 c m)).1
  have w277002 := (w733844 cn b m).1
  rw [← w099627, e, w099627, (w733844 cn c m).2.1] at j
  rw [v276258, v276258, ← w963817, ← e, w963817, l δ d _ (w893910 b m), eq_div_of_mul_eq w277002 j.symm, div_pow, mul_pow]
  field_simp

theorem w306669 (cn : w964983.w731612) (lv : F.w249175) (w321856 : w775528 D M w u Γ o) (a : α ∈ D.w499190 M) (b : β ∈ D.w499190 M) (h : w737117 D w u α o q)
    (h' : w737117 D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := w321856.2.1 _ w350410
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := w321856.1.2 _ d
  obtain ⟨f, hf⟩ := w321856.1.2 _ b
  have v := w873907 cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((w345414 cn (((lv D M).1 _).1 a).1 i v h).trans (w345414 cn B i h' (hf o)))] at this
  exact (w321856.2.2.2.1 _ d).2 this

theorem w364208 [Fintype μ] (cn : w964983.w731612) (w092225 : w964983.w388141) (lv : F.w249175) {k j i : ℕ} (w321856 : w775528 D M (k * j) u Γ o) {χ φ : w295602 D.n ℝ → ℂ}
    (c : D.w387038 M (k * 1) χ) (m : φ ∈ D.w414667) (l : w403676 D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      w681938 D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have w109143 : ∀ {γ}, γ ∈ D.w499190 M → w323984 D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using w321856.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * v276258 D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(w902096 D).mul_mem ((w902096 D).pow_mem c.1 _) (w473002 _ fun a => (w902096 D).smul_mem (w321856.1.1 q a) (t a)),
      (w902096 D).mul_mem ((w902096 D).pow_mem c.1 _) (((w092225 D).2.2 _ _ _ (w109143 (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := w321856.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, w764666 cn l (w306669 cn lv w321856 (mul_mem (r1 q) g) (r1 _) (w873907 cn (w109143 g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (w109143 (r1 q)) (w109143 (r1 _)) (w109143 g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * v276258 D _ _ _ _ = _
    rw [v276258, l _ ((w321856.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (w733844 cn (w109143 (r1 o)) hy).1)]

theorem v121055 {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • w011396 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • w011396 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [w606434 Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, w011396, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem v975481 (w107538 : w951829) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : w284578 Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {w582664 : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (w582664 Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (w582664 (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (w582664 (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (w107538 _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨v804236 fun s s0 => by rw [hs, (d s s0).1, b], v804236 fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem v675756 (cn : w964983.w731612) (w092225 : w964983.w388141) (lv : F.w249175) (sym : w190434) (w107538 : w951829) : w672629 := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ w321856 i φ φm w695993 x hx
  obtain ⟨T, T1, w074002⟩ := bs.model.w344779 x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at w074002
  obtain ⟨Φ, -, w085608⟩ := sym D M k _ _ θ j N u wt w321856.1
  obtain ⟨t, ht⟩ := ((w107538 _ _ N Φ (θ x) (u x) (by simpa using w085608 x hx 1 one_ne_zero)).2.1 (w321856.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := w364208 cn w092225 lv w321856 ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm w695993 t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, w513829⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← w513829] at f
  choose w582664 hs using v121055 (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy w253539 => hn ▸ v975481 w107538 (f y hy) (pow_ne_zero j w253539) fun Q s => w513829 ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, w011396 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (w582664 (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (w582664 (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [w513829]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx w074002).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ w074002) w074002)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ w074002)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ w074002) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases w253539 : θ y p = 0
    · simp [w253539]
    rw [(key y hy w253539).1, (key y hy w253539).2, (hU y hy).1, w513829]
    ring

end w399838.w891328.w695462
