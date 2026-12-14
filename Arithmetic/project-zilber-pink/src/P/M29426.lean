import P.M84930
import P.M55796
import P.M22991
import P.M09462

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w922160.w952924
open w581521 K w891328
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem v560712 {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : w524132 b)
    (l : r + m + n ≤ b) (d : w671894 b (· ∈ Y)) (p : v071449 b Φ) :
    w671894 (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : w219439 (w407511 B) r 0 := ⟨show r ≤ b by omega⟩
  have : w219439 (w407511 B) m 0 := ⟨show m ≤ b by omega⟩
  have : w219439 (w407511 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (w673381.v376620 (s := w407511 B) d).comp
  have := v921748.w130823 (s := w407511 B) p
  exact w078961 B
theorem w115076 (lv : w581521.F.w249175) (de : w951829) : w467069 := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d w603763 ⟨-, -, -, -, tr⟩ ⟨w353116, -⟩
  have lw : ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, θ (v089970 γ y) = D.w825404 (w964983.v930430 D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have w022064 : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, w891328.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (w353116 y v s s0)).1
  refine P.w377051 (?_ : w671894 (A 1 b) _) ((w975141 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := v560712 (n := 0) B (by omega) d w603763 _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((w022064 y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [w011396]⟩
  obtain ⟨q, hq⟩ := (w022064 y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := w964983.P.w893910 (((lv D M).1 γ).1 g).1 hy
  have w : D.w825404 (w964983.v930430 D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨v089970 γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (v089970 γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (v089970 γ y) p ^ 1 * θ (v089970 γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem v720774 {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : w524132 b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : w671894 b (· ∈ Y)) (p : ∀ m, v071449 b (a m)) :
    w671894 (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : w219439 (w407511 B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) r 0 := ⟨show r ≤ b by omega⟩
  have : w219439 (w407511 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (w673381.v376620 (s := w407511 B) d).comp
  have := fun m => v921748.w130823 (s := w407511 B) (p m)
  exact w078961 B
theorem w842954 : w746364 := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.w377051 (?_ : w671894 (A 1 b) _) ((w975141 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, w085608, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := v720774 (Y := {w | w547025 D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [w228282.w145791 (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, w271445⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have w630743 := pow_ne_zero l w271445
  have x0 := mul_ne_zero w085608 (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero w271445 w630743))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) w630743), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem w744206 (fl : K.w663842) (w085240 : K.w061500) : w199456 := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | w123946 ((w975141 B).v836415 3) z} ((w975141 B).w774495 3) fun _ h => h
  have w283160 := w060607.w214441 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (w060607.w758391 h (w060607.w214441 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have w057762 := fun G : MvPolynomial (Fin r) ℂ => w558391.w057762 (c := (w975141 B).v836415 4) (G := G) w085240 a3 (o097893 (w975141 B) _ 9) (o097893 (w975141 B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, w117227 b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, w117227 (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, w087246, w105579⟩ := Q.H.v600458 B h.card (w909238.w813371.w313822 B p0 p1 p2) u
    (w057762 G w087246).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [w105579])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans w283160, h.form.imp fun _ u => ⟨u.1, u.2.1.trans w283160, u.2.2⟩, h.ne, h.sep,
    w558391.w728843 (w060607.w758391 a1 ((w975141 B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end w399838.w922160.w952924
