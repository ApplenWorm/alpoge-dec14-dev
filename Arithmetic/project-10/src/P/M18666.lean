module
public import P.M85885
public import P.M76262
public import P.M06200

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w539898 {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y := by
  intro Q hQ
  rw [w606670] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem w382794 {M : Submodule K (v129527 K dep)} {x y : v129527 K dep} {s t : ℝ} (hy : y ∈ w271546 p dep K 1 t)
    (hx : x ∈ M * w271546 p dep K 1 s) : y * x ∈ M * w271546 p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * w271546 p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (w294710 hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem w050840 {M M' N N' : Submodule K (v129527 K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ w573381 => Submodule.mul_mem_mul (h₁ hu) (h₂ w573381)

theorem w218764 {n : ℕ} {κ : Type} (r : w300491 p κ (v129527 K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w539898 (by exact_mod_cast h)))

variable [CharP K p]

theorem w007434 {n : ℕ} {κ : Type} (r : w300491 p κ (w007973 K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    w717044 p K n t b r ≤ w717044 p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (w539898 (by exact_mod_cast h)))

theorem w571538 {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    w199037 p (fun _ : ι => n) K h ∈ w271546 p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using w439130.w966260.w249689.w094907 (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem w880911 {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      w445050 p K n (β := β) den = w199037 p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (w007973 K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (w007973 K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (w007973 K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a))) =
        (w199037 p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [w092630, f, w199037, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, w092630, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, w199037, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem w311959 {n : ℕ} {σ α β : Type} (e : σ → α) (Q : w007973 K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [w626043, w626043, w626043, rename_rename]
  rfl

end

theorem w463631 : w841411 := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT w775492 hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, w887421, -⟩ := hT p K n
  obtain ⟨w885015, w928198, -, -, -⟩ := w887421 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨w499826, -, -, w719217, -⟩ := w887421 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', w923923, hI'⟩ := w928198 I
  obtain ⟨h₀, hh₀, hd₀⟩ := w880911 (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := w445050 p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ w271546 p _ K 1 k := by
    rw [hd₀]
    exact w539898 (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (w571538 hn _)
  have w912812 : q ∈ w271546 p _ K 1 k := w885015 1 k Q (w606670.2 fun b hb => (w423200.1 hQ b hb).le.trans hγ)
  have w044316 : a' ∈ w271546 p _ K 1 k := w499826 1 k A hA
  have w490760 : pull p K n Sum.inl (w199037 p _ K h₀) = d := by rw [w719217, hd₀]
  have w419551 : pull p K n Sum.inl (pull p K n e Q) = q := (w311959 e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨w910061, hbc⟩ : ∃ w910061, w910061 = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨w382967, w682459⟩ : ∃ w382967, w382967 = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have w070237 : θ ≤ m := by omega
  have w816919 : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have w310338 : θ ≤ b' := w070237.trans w816919
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have w036701 : w138053 p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have w767568 : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ w271546 p _ K 1 b' := by
    refine Submodule.sub_mem _ (w539898 ?_ (w294710 (w539713 hdk _) (w539713 w912812 _)))
      (w539898 ?_ (w294710 (w539713 w044316 _) (w539713 hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (w199037 p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, w490760, w419551] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have w163184 := hS.w717044 b' _ w310338 w767568 w036701
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ w382967 * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, w682459, pow_add, pow_add]
    ring
  rw [hsplit] at w163184
  have w713593 : d ^ (n * (b' - θ)) * a' ^ m ∈ w271546 p _ K 1 w910061 := by
    refine w539898 ?_ (w294710 (w539713 hdk _) (w539713 w044316 _))
    have h1 : n * (b' - θ) * k + m * k ≤ w910061 := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have w663229 : θ - 1 + 1 = θ := by omega
  have w619423 : w717044 p K n θ b' (rel p K n den num) * w271546 p _ K 1 (b' + n * k * b' : ℕ) ≤
      w717044 p K n ((θ - 1 + 1 : ℕ) : ℝ) w910061 (rel p K n den num) * w271546 p _ K 1 w910061 := by
    rw [w663229]
    refine w050840 (w007434 _ _ ?_) (w539898 ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ w910061 := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := w775492 hT p K n α β den num k w382967 (θ - 1) w910061 (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    w713593 (w619423 w163184) (by rw [w923923]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [w663229, ← hd] at hout
  have w130821 : w382967 * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : w382967 = n * b' + j * m := by
      rw [w682459, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel w310338]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, w771857, ← hm]
    simpa [hb'] using h3
  have w317558 := w382794 (w539713 hdk (E - w382967 * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel w130821] at w317558
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine w050840 (sup_le_sup ?_ (w218764 _ ?_)) (w539898 ?_) w317558
  · apply le_of_eq
    rw [w313231, hcast, hY, hm]
  · have h1 : (k + 2) * w910061 = w692957 n k θ a := by rw [w692957, ← hm, hbc, hb']; ring
    calc w910061 ≤ (k + 2) * w910061 := Nat.le_mul_of_pos_left w910061 (by omega)
      _ = w692957 n k θ a := h1
      _ ≤ w692957 n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * w910061 = w692957 n k θ a := by rw [w692957, ← hm, hbc, hb']; ring
    have w775177 : E = w382967 * θ + (E - w382967 * θ) := (Nat.add_sub_cancel' w130821).symm
    have h2 : ((k + 2) * w910061 + k * w382967 * θ : ℕ) + (E - w382967 * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * w910061 + k * w382967 * θ + (E - w382967 * θ) * k = w692957 n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [w775177]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end w439130.w966260.w279396
