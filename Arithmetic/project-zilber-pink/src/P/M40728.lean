import P.M54078
import P.M88753
import P.M78078
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ}

def w427383 (o : w570889 r) : Fin r → ℂ := fun j => (v821038 o j : ℂ)
def w226452 (T : w300491 (g + r)) (o : w570889 r) : Fin g → ℂ := w476996 T *ᵥ w427383 o
def v385319 (S : w300491 r) (o : w570889 r) : ℂ := w427383 o ⬝ᵥ S *ᵥ w427383 o / 2
def v546566 (T : w300491 (g + r)) (o : w570889 r) : ℂ := v385319 (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) o

theorem w098123 {T : w300491 (g + r)} (h : T.IsSymm) (p : Fin g → ℂ) (q : Fin r → ℂ) :
    Fin.append p q ⬝ᵥ T *ᵥ Fin.append p q = p ⬝ᵥ v918804 T *ᵥ p + 2 * (p ⬝ᵥ w476996 T *ᵥ q) +
      q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q := by
  have e : ∑ i, q i * ∑ j, T (Fin.natAdd g i) (Fin.castAdd r j) * p j =
      ∑ j, p j * ∑ i, T (Fin.castAdd r j) (Fin.natAdd g i) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h.apply (Fin.castAdd r j)]; ring
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib,
    v918804, w476996, submatrix_apply, e]
  ring
theorem w242063 (p b : Fin g → ℂ) (q : Fin r → ℂ) : Fin.append p q ⬝ᵥ Fin.append b 0 = p ⬝ᵥ b := by
  simp [dotProduct, Fin.sum_univ_add]
theorem term {T : w300491 (g + r)} (h : T.IsSymm) {u a b : Fin (g + r) → ℂ} {p a' b' : Fin g → ℂ} {q : Fin r → ℂ}
    (hu : u = Fin.append p q) (ha : a = Fin.append a' q) (hb : b = Fin.append b' 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (p ⬝ᵥ v918804 T *ᵥ p / 2 + p ⬝ᵥ (b' + w476996 T *ᵥ q) - a' ⬝ᵥ b' / 2) *
      ex (q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q / 2) := by
  rw [hu, ha, hb, w098123 h, w242063, w242063, ← w994896.w958366, dotProduct_add]
  congr 1
  ring
theorem w210605 {T : w300491 (g + r)} (h : T.IsSymm) (o : w570889 r) (c : w529675 g M) :
    w228282.co M T (o, c) = w317680 M (v918804 T) c (w226452 T o) * ex (v546566 T o) := by
  have e : ∀ j, -((o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0 : ℚ) : ℂ) = w427383 o j := fun j => by
    rcases o with _ | p
    · simp [w427383, v821038]
    · simp only [w427383, v821038, Option.elim]
      split_ifs <;> simp
  rw [w317680, w151571, ← tsum_mul_right]
  refine tsum_congr fun n => term h (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, e,
      zero_add, Rat.cast_zero, Pi.zero_apply]
theorem w915305 {τ : w300491 g} (h : τ ∈ w499241 g) (c : w529675 g M) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => w317680 M τ c (z + s • v) := by
  rw [w954241.w014161]
  exact w954241.w735516 h _ z v
theorem w521492 {T : w300491 (g + r)} (h : T.IsSymm) (c : w529675 g M) : w228282.co M T (none, c) = w814753 M (v918804 T) c := by
  have : w427383 (none : w570889 r) = 0 := funext fun _ => Rat.cast_zero
  rw [w210605 h, v546566, v385319, w226452, this, mulVec_zero, mulVec_zero, dotProduct_zero, zero_div, w994896.w287139, mul_one]
  simp only [w317680, w151571, add_zero]
  rfl

def w754461 (T Δ : w300491 (g + r)) (S : w300491 r) (s : ℂ) : w300491 (g + r) := T + s • Δ + s ^ 2 • v394629 g S
theorem w621950 (T Δ : w300491 (g + r)) (s : ℂ) : w754461 T Δ 0 s = T + s • Δ := by simp [w754461, v394629]
theorem w498731 (T : w300491 (g + r)) (S : w300491 r) : w754461 T 0 S 1 = T + v394629 g S := by simp [w754461]
theorem w486723 (T Δ : w300491 (g + r)) (S : w300491 r) : w754461 T Δ S 0 = T := by simp [w754461]
theorem w329186 {T Δ : w300491 (g + r)} {S : w300491 r} (hT : T ∈ w982834 g r) (hΔ : Δ.IsSymm) (h0 : v918804 Δ = 0) (hS : S.IsSymm) (s : ℂ) :
    w754461 T Δ S s ∈ w982834 g r ∧ ∀ o (c : w529675 g M), w228282.co M (w754461 T Δ S s) (o, c) =
      w317680 M (v918804 T) c (w226452 T o + s • w226452 Δ o) * ex (v546566 T o + s * v546566 Δ o + s ^ 2 * v385319 S o) := by
  have a0 : (w754461 T Δ S s).IsSymm := (hT.1.add (hΔ.smul s)).add
    (((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _).smul _)
  have a1 : v918804 (w754461 T Δ S s) = v918804 T := by
    ext i j
    have : Δ (Fin.castAdd r i) (Fin.castAdd r j) = 0 := congrFun (congrFun h0 i) j
    simp [v918804, w754461, v394629, this]
  have a2 : w476996 (w754461 T Δ S s) = w476996 T + s • w476996 Δ := by
    ext i j
    simp [w476996, w754461, v394629]
  have a3 : (w754461 T Δ S s).submatrix (Fin.natAdd g) (Fin.natAdd g) = T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
      s • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + s ^ 2 • S := by
    ext i j
    simp [w754461, v394629]
  refine ⟨⟨a0, (show v918804 _ ∈ w499241 g from a1.symm ▸ hT.2)⟩, fun o c => ?_⟩
  rw [w210605 a0, a1, w226452, a2, v546566, a3]
  simp only [w226452, v546566, v385319, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

theorem w165010 (a : w570889 r → ℂ) (h : a none = 0) : ∃ S : w300491 r, S.IsSymm ∧ ∀ o, v385319 S o = a o := by
  let b : Fin r → Fin r → ℂ := fun i j => a (some ⟨(min i j, max i j), min_le_max⟩)
  have bs : ∀ i j, b j i = b i j := fun i j => congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
  refine ⟨Matrix.of fun i j => if i = j then 2 * b i i else b i j - b i i - b j j, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e]; rfl
    · simp only [transpose_apply, of_apply, if_neg e, if_neg (Ne.symm e), bs i j]
      ring
  rintro (_ | ⟨⟨i, j⟩, hij⟩)
  · rw [h, v385319, show w427383 (none : w570889 r) = 0 from funext fun _ => Rat.cast_zero, zero_dotProduct, zero_div]
  have e0 : a (some ⟨(i, j), hij⟩) = b i j :=
    congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_eq_left hij).symm (max_eq_right hij).symm))
  rw [e0, v385319]
  clear_value b
  by_cases e : i = j
  · subst e
    have : w427383 (some ⟨(i, i), hij⟩) = Pi.single i 1 := funext fun l => by
      by_cases h : l = i <;> simp [w427383, v821038, h]
    rw [this]
    simp
  · have : w427383 (some ⟨(i, j), hij⟩) = Pi.single i 1 + Pi.single j 1 := funext fun l => by
      by_cases h : l = i <;> by_cases h' : l = j <;> simp_all [w427383, v821038]
    rw [this]
    simp only [mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, Pi.add_apply, col_apply, of_apply, one_mul,
      if_true, if_neg e, if_neg (Ne.symm e), bs i j]
    ring

section line
variable {τ : w300491 g} (h : τ ∈ w499241 g) {c₁ : w529675 g M} (z v : Fin g → ℂ)
def w544176 (M : ℕ) (τ : w300491 g) (c : w529675 g M) (z v : Fin g → ℂ) : ℂ → ℂ := logDeriv fun s : ℂ => w317680 M τ c (z + s • v)
include h
theorem w764824 {s : ℂ} (h0 : w317680 M τ c₁ (z + s • v) ≠ 0) (e : w529675 g M) :
    HasDerivAt (fun s : ℂ => w317680 M τ e (z + s • v) / w317680 M τ c₁ (z + s • v)) (v974390 M τ c₁ (z + s • v) v e) s := by
  unfold v974390
  rw [w954241.w014161] at h0 ⊢
  exact w954241.w764824 h v h0 e
theorem w584159 (h0 : w317680 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), w317680 M τ c₁ (z + s • v) ≠ 0 :=
  (w915305 h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
theorem w769333 {s : ℂ} (h0 : w317680 M τ c₁ (z + s • v) ≠ 0) : AnalyticAt ℂ (w544176 M τ c₁ z v) s :=
  ((w915305 h c₁ z v).analyticAt s).deriv.div ((w915305 h c₁ z v).analyticAt s) h0
theorem w702348 {s : ℂ} (h0 : w317680 M τ c₁ (z + s • v) ≠ 0) : HasDerivAt (w544176 M τ c₁ z v) (v720774 M τ c₁ (z + s • v) v) s := by
  refine (w769333 h z v h0).differentiableAt.hasDerivAt.congr_deriv (Eq.symm ?_)
  have e : (logDeriv fun t : ℂ => w317680 M τ c₁ (z + s • v + t • v)) = fun t => w544176 M τ c₁ z v (s + t) := funext fun t => by
    simp only [add_assoc, ← add_smul]
    exact congrArg (· / _) (deriv_comp_const_add (fun s : ℂ => w317680 M τ c₁ (z + s • v)) s t)
  rw [v720774, e, deriv_comp_const_add, add_zero]
theorem w004481 {s : ℂ} (h0 : w317680 M τ c₁ (z + s • v) ≠ 0) {e : w529675 g M} (h1 : w317680 M τ e (z + s • v) ≠ 0) :
    (w317680 M τ e (z + s • v) / w317680 M τ c₁ (z + s • v))⁻¹ * v974390 M τ c₁ (z + s • v) v e = w544176 M τ e z v s - w544176 M τ c₁ z v s := by
  rw [← (w764824 h z v h0 e).deriv, ← div_eq_inv_mul]
  exact logDeriv_div s h1 h0 (w915305 h e z v s) (w915305 h c₁ z v s)
theorem w448108 {s : ℂ} (h0 : w317680 M τ c₁ (z + s • v) ≠ 0) (a b c : ℂ) :
    HasDerivAt (fun s : ℂ => w317680 M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c))
      (w317680 M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c) * (w544176 M τ c₁ z v s + 2 * Real.pi * I * (b + 2 * s * c))) s := by
  have a1 : HasDerivAt (fun s : ℂ => a + s * b + s ^ 2 * c) (b + 2 * s * c) s :=
    ((((hasDerivAt_id s).mul_const b).const_add a).add ((hasDerivAt_pow 2 s).mul_const c)).congr_deriv (by simp)
  refine ((w915305 h c₁ z v s).hasDerivAt.mul (a1.const_mul (2 * Real.pi * I)).cexp).congr_deriv ?_
  rw [w544176, logDeriv_apply, ex]
  field_simp
end line

theorem w114956 {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (e : ι → ℤ) (L : ι → ℂ) {s : ℂ} (h0 : ∀ i, f i s ≠ 0)
    (h : ∀ i, HasDerivAt (f i) (f i s * L i) s) :
    HasDerivAt (fun s => ∏ i ∈ t, f i s ^ e i) ((∏ i ∈ t, f i s ^ e i) * ∑ i ∈ t, e i * L i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (((hasDerivAt_zpow (e a) (f a s) (.inl (h0 a))).comp s (h a)).mul ih).congr_deriv ?_
    rw [zpow_sub_one₀ (h0 a), Function.comp_apply]
    have := h0 a
    field_simp

section tr
variable {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
abbrev v387176 (𝒰 : Ultrafilter ℕ) : (ℕ → ℂ) →+* Germ (𝒰 : Filter ℕ) ℂ := Germ.coeRingHom _
def w062698 (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) : Subring (ℂ → ℕ → ℂ) where
  carrier := {φ | ∃ d : ℕ → ℂ, δ (v387176 𝒰 (φ 0)) = v387176 𝒰 d ∧ ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0}
  mul_mem' := fun {φ ψ} ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * ψ 0 + φ 0 * d', by
    rw [Pi.mul_apply, map_mul, δ.leibniz, a, a', map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]; ring,
    (b.and b').mono fun _ h => h.1.mul h.2⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d + d', by rw [Pi.add_apply, map_add, map_add, a, a', map_add],
    (b.and b').mono fun _ h => h.1.add h.2⟩
  neg_mem' := fun ⟨d, a, b⟩ => ⟨-d, by rw [Pi.neg_apply, map_neg, map_neg, a, map_neg], b.mono fun _ h => h.neg⟩
  one_mem' := ⟨0, by rw [Pi.one_apply, map_one, δ.map_one_eq_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
  zero_mem' := ⟨0, by rw [Pi.zero_apply, map_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
variable {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)}
theorem w282048 {a : ℕ → ℂ} (h : δ (v387176 𝒰 a) = 0) : (fun _ => a) ∈ w062698 δ :=
  ⟨0, h.trans (map_zero _).symm, .of_forall fun _ => hasDerivAt_const _ _⟩
theorem w646262 {ι : Type} {x : ι → ℂ → ℕ → ℂ} (h : ∀ i, x i ∈ w062698 δ) (P : MvPolynomial ι ℚ) :
    (fun s m => aeval (fun i => x i s m) P) ∈ w062698 δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact w282048 ((congrArg δ ((v387176 𝒰).map_rat_algebraMap a)).trans
      (δ.map_algebraMap ⟨algebraMap ℚ _ a, by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a⟩))
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem w194181 {φ : ℂ → ℕ → ℂ} (h : φ ∈ w062698 δ) {d : ℕ → ℂ} (hd : ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0) :
    δ (v387176 𝒰 (φ 0)) = v387176 𝒰 d :=
  let ⟨_, a, b⟩ := h
  a.trans (Germ.coe_eq.2 ((b.and hd).mono fun _ h => h.1.unique h.2))
theorem w864188 {ι : Type} (x : ι → ℕ → ℂ) (P : MvPolynomial ι ℚ) :
    v387176 𝒰 (fun m => aeval (fun i => x i m) P) = aeval (fun i => v387176 𝒰 (x i)) P := by
  rw [← w124476]
  exact congrArg _ (funext fun m => (w124476 (Pi.evalRingHom (fun _ => ℂ) m) x P).symm)
end tr

def w902116 {X : Type} (c₀ : w570889 r → w529675 g M) (e : X → w570889 r → ℤ) (T : w300491 (g + r)) : w247873 g r M ⊕ X → ℂ :=
  Sum.elim (fun p => w228282.co M T p / w228282.co M T (p.1, c₀ p.1)) fun χ => ∏ o, w228282.co M T (o, c₀ o) ^ e χ o
def w728383 (𝔲 : Sub r) (e : w570889 r → ℤ) : Prop := ∑ o, e o = 0 ∧ ∀ S ∈ 𝔲, ∑ o, (e o : ℚ) * o.elim 0 (w693447 S) = 0
def w410146 : Prop := ∀ g r M (𝔲 : Sub r) (D : v974137 g r M 𝔲) (E : w870640) V (c₀ : w570889 r → w529675 g M),
  F.v556251 (w982834 g r) (F.w704162 D.θ E) V → ∃ (e : Fin D.n → w570889 r → ℤ)
    (𝒢 : Set (MvPolynomial (w247873 g r M ⊕ Fin D.n) E.toSubfield)), (∀ i, w728383 𝔲 (e i)) ∧ ∀ T ∈ V,
    (∀ o, w228282.co M T (o, c₀ o) ≠ 0) → (∀ f ∈ 𝒢, aeval (w902116 c₀ e T) f = 0) ∧ ∀ (Δ : w300491 (g + r)) (S : w300491 r), Δ.IsSymm →
      v918804 Δ = 0 → S.IsSymm → w740649 𝔲 V T → (∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (w902116 c₀ e (w754461 T Δ S s)) f = 0) →
      ∀ (X : Type) (e' : X → w570889 r → ℤ), (∀ χ, w728383 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), w902116 c₀ e' (w754461 T Δ S s) j = w902116 c₀ e' T j
def w540499 : Prop := ∀ r (𝔲 : Sub r) (s : Finset (w892880 r)), Function.Bijective (fun (S : 𝔲) (m : s) => w693447 S.1 m.1) →
  ∃ e : w892880 r → w570889 r → ℤ, ∀ μ, w728383 𝔲 (e μ) ∧ (μ ∉ s → e μ (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e μ (some μ') = 0

end w228282.w642562.w231710
