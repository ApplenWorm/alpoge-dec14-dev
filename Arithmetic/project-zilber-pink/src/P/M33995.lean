import P.M84997
import P.M35441
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def w732858 (N : ℕ) (τ : w300491 g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((w871141 G * τ).trace / (2 * N ^ 2))
theorem w010521 (τ : w300491 g) (G G' : Matrix (Fin g) (Fin g) ℤ) : w732858 N τ (G + G') = w732858 N τ G * w732858 N τ G' := by
  simp [w732858, add_mul, add_div, w958366]
def w005243 (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : w300491 g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ w499241 g,
      HasSum (fun ξ => b ξ * w732858 N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * w732858 N τ (G ξ)) (F' τ)
theorem w906320 (c : ℂ) : w005243 (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [w732858, w287139] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem w005243.add {F F' H H' : w300491 g → ℂ} (h : w005243 N σ F F') (h' : w005243 N σ H H') :
    w005243 N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨w264715, G', b', w747348, w583709, w462446⟩ := h'
  refine ⟨Ξ ⊕ w264715, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, w747348], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (w462446 τ hτ).1, HasSum.sum (a3 τ hτ).2 (w462446 τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((w583709 C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem w443232 {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem w620528 {Ξ w264715 : Type} {f : Ξ → ℂ} {f' : w264715 → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × w264715 => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem w005243.mul {F F' H H' : w300491 g → ℂ} (h : w005243 N σ F F') (h' : w005243 N σ H H') :
    w005243 N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨w264715, G', b', w747348, w583709, w462446⟩ := h'
  refine ⟨Ξ × w264715, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (w747348 _).2⟩,
    fun C => ((a2 C).prod (w583709 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (w747348 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (w747348 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [w010521, mul_mul_mul_comm (b _)] using w620528 (a3 τ hτ).1 (w462446 τ hτ).1
  · simpa only [w010521, map_mul, mul_mul_mul_comm (σ (b _))] using w620528 (a3 τ hτ).2 (w462446 τ hτ).2
theorem w322164 {κ : Type} {f f' : w300491 g → κ → ℂ} (h : ∀ c, w005243 N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : w005243 N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using w906320 c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem w005243.v665726 (hN : 0 < N) {F F' : w300491 g → ℂ} (h : w005243 N σ F F') (h0 : ∀ τ ∈ w499241 g, F τ = 0) {τ : w300491 g}
    (hτ : τ ∈ w499241 g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := w020096 (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : w300491 g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ w499241 g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, w732858, w732858, ← w958366]
    congr 2
    have e1 : (w871141 (G ξ) * S).trace = (w871141 (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← w425287, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (w871141 (G ξ) * Sᵀ).trace = w684624 (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ v054026 t := by
      simp [trace, mul_apply, dotProduct, w252276, v054026, S, w899086, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * w732858 N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * w732858 N τ G₀)).2 ?_
      refine w443232 (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show w732858 N τ G₀ ≠ 0 from w714227 _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * w732858 N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine w443232 h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def v201174 (g : ℕ) (k : ℤ) : v460876 g ℤ := fromBlocks (k • 1) 0 0 1
theorem w228637 (k : ℤ) (y : w613553 g → ℤ) : (v201174 g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [v201174, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem w193863 (k : ℤ) (y : w613553 g → ℤ) : (v201174 g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [v201174, fromBlocks_mulVec]
theorem w647321 : v201174 g 1 = 1 := by simp [v201174]
theorem w109621 (hN : 0 < N) (τ : w300491 g) (y : w613553 g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • w684624 (v201174 g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        w732858 N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • w684624 (v201174 g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • w684624 (y ∘ .inl) := by
    rw [← w959317, ← w228637]; rfl
  have e2 : ((N : ℂ)⁻¹ • w684624 (v201174 g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • w684624 (y ∘ .inr) := by rw [← w193863 k y]; rfl
  have w694113 : w684624 n - (N : ℂ)⁻¹ • w684624 (y ∘ .inr) = (N : ℂ)⁻¹ • w684624 ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, w959317, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, w694113, w732858, ← w958366]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have w033666 : (w871141 (vecMulVec w w) * τ).trace = w684624 w ⬝ᵥ τ *ᵥ w684624 w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, w252276, w899086, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [w033666, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, w951634]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem w433232 (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : w613553 g → ℤ) :
    w005243 N σ (fun τ => w864701 τ ((N : ℂ)⁻¹ • w684624 y)) fun τ => w864701 τ ((N : ℂ)⁻¹ • w684624 (v201174 g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (w942234 hτ ((N : ℂ)⁻¹ • w684624 y)).of_norm.hasSum
    refine w443232 this fun n => ?_
    have := w109621 hN τ y 1 n
    rwa [w647321, one_mulVec, Int.cast_one] at this
  · have := (w942234 hτ ((N : ℂ)⁻¹ • w684624 (v201174 g k *ᵥ y))).of_norm.hasSum
    refine w443232 this fun n => ?_
    rw [w109621 hN, w137244 hk]

end w810138.w994896
