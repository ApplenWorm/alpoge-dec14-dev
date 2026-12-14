import P.M86570
import P.M60607
import P.M46591
import P.M28293
import P.M02552

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 NumberField CategoryTheory AlgebraicGeometry w544855 MvPolynomial
open scoped Pointwise

namespace w978900

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (w811617 (Fin g))} {q : ℕ}

theorem w008285 : w463289 Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [v159054, ex]⟩

theorem w574805 {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, w463289 Ω L q (f b)) :
    w463289 Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w008285 : w463289 Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end w978900

open w978900 in
theorem w931816 : w166705 → w978900 := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let w002935 : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.v586606 (μ j)
  have w099954 (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : w002935 (some μ) x = ∏ j, Z.v586606 (μ j) x :=
    Finset.prod_apply ..
  have w887369 (o) : w463289 X.Ω X.lattice ((s + s) ^ 2) (w002935 o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := w574805 Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (w887369 o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, w002935 o x = E x * h o (w443008 X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (w040329 x.1 ⬝ᵥ w443008 X.Ω x)), fun x => w384488 _, he⟩
  obtain ⟨R, hR⟩ := X.w499241.w867373
  have w846338 (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, w443008 X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, w099954, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (w443008 X.Ω x)) := by
    rw [Z.w673644, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (w443008 X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := w748901 (A := w357067.w664428.w321856 A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K w340002))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (w846338 (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (w443008 X.Ω (a j))) (fun j => (congrArg w300491.v207258 (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (w443008 X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have w850144 : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K w340002)) = e.comp (algebraMap K w340002) := RingHom.ext hτ
      have w816915 : w756521 (τ : ℂ →+* ℂ) ≫ (Z.cover x).v207258 = (Z.cover x).v207258 := by rw [cover]; exact hp
      have w660804 : w756521 (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).v207258 = (Z.cover (-x)).v207258 := by
        have h1 : w300491.map A (τ : ℂ →+* ℂ) w850144 (Z.cover x) = Z.cover x := w300491.ext w816915
        rw [map_neg]
        exact congrArg w300491.v207258 ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : w123946.v209447 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : w756521 (τ : ℂ →+* ℂ) ≫ (Z.cover y).v207258 = (Z.cover y).v207258) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := w123946.v209447.w588642.map co (τ : ℂ →+* ℂ) (Z.w817967 y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (w123946.v209447.w588642.smul co (Z.w817967 y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, w366084, hl₁⟩ := scale x w816915
      obtain ⟨l₂, w420440, hl₂⟩ := scale (-x) w660804
      have w435872 (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (w002935 (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * w002935 (some μ) x := by
        have w322138 (i : Fin 4 → Fin m) : τ (Z.v586606 i x) = (l₁ * l₂) ^ 2 * Z.v586606 i x := by
          simp only [w890608.v586606, map_mul, hl₁, hl₂]
          ring
        rw [w099954, map_prod, Finset.prod_congr rfl fun j _ => w322138 (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (w443008 X.Ω x) = (E x)⁻¹ * w002935 (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, w435872, w435872,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero w366084 w420440)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show w002935 none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have w473819 (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (w443008 X.Ω (x + (k : ℝ) • w502884 l))) = c • fun o => h o (w443008 X.Ω x) := by
    have mem : k • w647555 l ∈ X.lattice := X.exponent _ (w361434 l)
    have w795422 : v382633 (k • w647555 l) = (k : ℝ) • w502884 l := by rw [w882731, w135044]
    refine ⟨(E (x + (k : ℝ) • w502884 l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • w502884 l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((w887369 o).2 _ mem) x
    rw [w795422, v159054] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • w502884 l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (w384488 _) (w002935 o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, w846161⟩ := w123946.w843989 (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, w619250 2 X.Ω w = c • w619250 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := w846161 ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • w502884 l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have w119982 : (k : ℝ) • w502884 l = w502884 ((k : ℤ) • l) := by ext i <;> simp [w502884]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact w473819 _ l
    · rw [hx, w119982, hR]
      exact ⟨_, by rw [w784247 X.w499241, X.w499241.w520184 even_two, X.w499241.w176660, smul_smul, smul_smul]⟩
  have w507944 : AnalyticOnNhd ℂ (w619250 2 X.Ω) Set.univ := w706034 (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.w499241) 2
  have w824712 (w) : w619250 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, w784247 X.w499241]
    exact smul_ne_zero (inv_ne_zero (w384488 _)) (X.w499241.w937067 even_two two_ne_zero x)
  have w734517 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    w605986 isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have w058480 (w) : (fun o => h o w) ≠ 0 := fun h0 => (w846338 w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := v144735.w916092 (K := Unit) (J := Unit) (g := fun _ => w619250 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => w507944, fun w _ _ => w824712 w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.w499241.w768222 hc⟩ (fun _ => w734517) (fun w _ _ => w058480 w) cp
  obtain ⟨d, Q, rel⟩ := w978900.w131308 (x := fun w o => h o w)
    (fun o => w605986 isOpen_univ (hd o).differentiableOn) hS w846338
  have F₀ := w978900.w208553 (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = w002935 none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end w595962.v240081
