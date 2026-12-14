import P.M15561
import P.M04784
import P.M92031
import P.M10951
import P.M89814

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : w870640}
  [NumberField M] {E : ℚ → w340002} {θ : w811617 n → w340002} {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w123946.w829584 n)}
  {θ' : w811617 n' → w340002} {Φ' : v419327 M →* AddMonoid.End (w811617 n' ⧸ w123946.w829584 n')} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem w187678 (k : ℕ) (a : w811617 n) : v382633 (k • a) = (k : ℝ) • v382633 a := by ext <;> simp [v382633]

omit [DecidableEq n'] [Fintype n'] in
theorem w001332 (φ : w811617 n →ₗ[ℚ] w811617 n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (v382633 a) = v382633 (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => v382633 (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' v382633 w715514).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' v382633 w715514).toRatLinearMap.comp φ) fun i => by
      have : v382633 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [v382633, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (v382633 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem w145312 (h : w421579 Ω) (l : (n → ℤ) × (n → ℤ)) : v159054 1 ((2 : ℝ) • w502884 l) (w385834 Ω) = w385834 Ω := by
  have := h.w518426 ((2 : ℤ) • l)
  rw [w561525.w586524, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem w226908 (h : w421579 Ω) {u l : w811617 n} (hu : 2 • u ∈ w123946.w829584 n) (hl : l ∈ w123946.w829584 n) :
    v159054 1 (v382633 (2 • l)) (v159054 1 (v382633 u) (w385834 Ω)) = v159054 1 (v382633 u) (w385834 Ω) := by
  obtain ⟨z, hz⟩ := w938414.w622947 hu hl
  obtain ⟨x, hx⟩ := w663529.w495393.1 hl
  have := w883849 1 (v382633 u) (v382633 (2 • l)) (w385834 Ω)
  rw [w187678 2 l, hx, Nat.cast_ofNat, w145312 h] at this
  rw [w883849, w187678 2 l, hx, Nat.cast_ofNat, this, add_comm, w561525.w129431 (v382633 u)]
  congr 1
  refine w561525.w001669 z ?_
  rw [← hx, w561525.w370283, w561525.w129431, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← w134848, w187678, w561525.w370283]
  push_cast
  ring

theorem w488513 (h : v463352 Ω Ω' φ N) (w976298 : w421579 Ω) (w492681 : w421579 Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (v382633 a) = v382633 (φ i a)) ∧ ∀ u : ι → w811617 n', (∀ i, 2 • u i ∈ w123946.w829584 n') →
      w750543 Ω 1 (fun a => ∏ i, v159054 1 (v382633 (u i)) (w385834 Ω') (T i a)) ∧ ∀ l, v159054 1 (((2 * N : ℕ) : ℝ) • w502884 l)
        (fun a => ∏ i, v159054 1 (v382633 (u i)) (w385834 Ω') (T i a)) = fun a => ∏ i, v159054 1 (v382633 (u i)) (w385834 Ω') (T i a) := by
  choose T hT using fun i => w001332 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => w983094.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, w134848]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨w750543.v227210 w976298 (l := fun _ => 1) (fun _ => w492681)
    (fun _ => w492681.w499379.v159054 w492681 _) (fun i => (T i).toLinearMap) A (fun i x => w983094.induction_on
      (p := fun x => w443008 Ω' (T i x) = A i *ᵥ w443008 Ω x) x
      (isClosed_eq (by unfold w443008 w040329; fun_prop) (by unfold w443008 w040329; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := w663529.w831424 (w561525.w103710 l)
  have w247127 := w663529.w495393.2 ⟨l, hw⟩
  rw [v159054, ← s, ← hw, ← w187678, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (w226908 w492681 (hu i) (h.den i w w247127)) _

noncomputable def w743585 (E : ℚ → w340002) (θ : w811617 n → w340002) (b a : w811617 n) : w340002 := E (w419095 b a) * θ (a + b)

omit [DecidableEq n] in
theorem w751106 (k : w558391 e Ω c E θ) (b a : w811617 n) :
    v159054 1 (v382633 b) (w385834 Ω) (v382633 a) = c * e (w743585 E θ b a) := by
  rw [v159054, ← w715514, k.w456816, w743585, map_mul, k.ex, w134848, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem w736523 {m : ℕ} (b : w529675 n m) : v382633 (w837989 b) = v749107 b := by ext <;> simp [v382633, w837989, v749107]

theorem w551312 (k : w558391 e Ω c E θ) (a : w811617 n) (b : w529675 n 2) :
    w242173.K.v821038 2 Ω (v382633 ((2 : ℚ)⁻¹ • a)) b = c * e (w743585 E θ (w837989 b) a) := by
  rw [w242173.K.v821038, ← w187678, ← w736523, w751106 k, two_nsmul, ← add_smul]
  norm_num

theorem w335630 (k : w558391 e Ω c E θ) (a : w811617 n) : ∃ b : w529675 n 2, c * e (w743585 E θ (w837989 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.w937067 even_two two_ne_zero _)).imp fun b h => w551312 k a b ▸ h

theorem v463352.v588094 (h : v463352 Ω Ω' φ N) (w976298 : w421579 Ω) (k' : w558391 e Ω' c' E θ') :
    ∃ (y : w811617 n) (u : w811617 n') (d : ℂ), (2 * N) • y ∈ w123946.w829584 n ∧ 2 • u ∈ w123946.w829584 n' ∧
      ∀ a, w385834 Ω (v382633 a) = d * e (∑ b : w529675 n (2 * N),
        let x := (2 * N) • w837989 b
        E (x.1 ⬝ᵥ x.2 + w419095 x a + w419095 y (a + x)) *
          ∏ i, E (w419095 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := w488513 h w976298 k'.sg
  obtain ⟨β, hβ⟩ := w335630 k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => w837989 β) fun i => w938414.w454351 two_ne_zero _
  have v : ∀ a, ∏ i, v159054 1 (v382633 (w837989 β)) (w385834 Ω') (T i (v382633 a)) =
      c' ^ Fintype.card ι * e (∏ i, w743585 E θ' (w837989 β) (φ i a)) := fun a => by
    simp only [t1, w751106 k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, v159054 1 (v382633 (w837989 β)) (w385834 Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (v382633 a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using w561525.w451127 w976298 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (w561525.w502575 (m := 2 * N) (F := F)) (v382633 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-w837989 b, w837989 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (w938414.w454351 N2 b), w938414.w454351 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (v382633 (a - w837989 b))
  rw [Pi.smul_apply, v159054, ← w736523, ← w715514, sub_add_cancel, w134848, smul_eq_mul, w561525.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (w561525.w714227 _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : w502884 (w561525.up x) = v382633 ((2 * N) • w837989 x) := by
    rw [w187678, w736523, w561525.w971033, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((w561525.up x).1 ⬝ᵥ (w561525.up x).2 : ℤ) : ℂ) =
      (((2 * N) • w837989 x).1 ⬝ᵥ ((2 * N) • w837989 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • w837989 x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [w561525.up, dotProduct]
  simp only [Pi.smul_apply, w561525.S, v159054, smul_eq_mul, e₁, e₂, ← w736523, ← w715514, w134848, v]
  generalize (2 * N) • w837989 x = w, w837989 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← w561525.w958366, ← w561525.w958366, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← w561525.w958366]
  congr 2
  simp only [w419095, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end w892023
