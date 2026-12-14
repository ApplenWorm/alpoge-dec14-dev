module
public import P.M09187
public import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

namespace w180009

section w075803
variable {F : Type} [Field F] [NumberField F]

private theorem w677842 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem w718574 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (f a) (∑ i ∈ s, f i)]

private theorem w523381 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [w748277 (f a) (∏ i ∈ s, f i)]

private theorem w229109 (n : ℕ) : ht (n : F) ≤ n := by
  have h := w602686 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private theorem w915946 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) {h : ℝ}
    (hA : ∀ i j, ht (A i j) ≤ h) :
    ht A.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * h + 1) := by
  rw [Matrix.det_apply]
  refine (w718574 _ _).trans ?_
  have w220495 : ∀ σ : Equiv.Perm ι,
      ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) + Real.log 2 ≤ Fintype.card ι * h + 1 := by
    intro σ
    have hp : ht (∏ i, A (σ i) i) ≤ Fintype.card ι * h := by
      refine (w523381 _ _).trans ?_
      calc ∑ i, ht (A (σ i) i) ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hA _ _
        _ = Fintype.card ι * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs : ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ht (∏ i, A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
      · rw [e, one_smul]
      · rw [e, Units.neg_smul, one_smul, w120988]
    rw [hs]
    linarith [w677842]
  calc _ ≤ ∑ _σ : Equiv.Perm ι, ((Fintype.card ι : ℝ) * h + 1) :=
        Finset.sum_le_sum fun σ _ => w220495 σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem w574052 {p : F[X]} {s : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ s)
    (hc : ∀ j, ht (p.coeff j) ≤ H) {c : F} (w702812 : ht c ≤ H) :
    ht (p.eval c) ≤ ((s + 1) * (s + 1) : ℕ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by omega)]
  refine (w718574 _ _).trans ?_
  have w220495 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ ((s + 1 : ℕ) : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := w748277 (p.coeff i) (c ^ i)
    rw [w773028] at h1
    have h2 := hc i
    have h0 := w552000 c
    have h3 : (i : ℝ) * ht c ≤ s * H := by nlinarith
    have := w677842
    push_cast
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) * (1 + H)) := Finset.sum_le_sum w220495
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end w075803

section w861794

private theorem w714727 {G : ℕ → ℕ} (hG : w767388 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w245978 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (w714727 hG j b)
    · rw [le_antisymm h h']

private theorem w968255 {G : ℕ → ℕ} (hG : w767388 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w245978 hG h b)

private theorem w601569 {G : ℕ → ℕ} (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := w968255 hG hx (le_max_left i j)
  have hy' := w968255 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w714432 {G : ℕ → ℕ} (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := w968255 hG hx (le_max_left i j)
  have hy' := w968255 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w101193 {G : ℕ → ℕ} (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := w968255 hG hx (le_max_left i j)
  have hy' := w968255 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w980010 {G : ℕ → ℕ} (hG : w767388 G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w801758 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    g ^ 3 * (2 * g + 1) + g * (2 * g + 3) + 2 ≤ G^[99] g ∧
      g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 ≤ G^[99] g := by
  have hg0 : g ≤ G^[0] g := le_rfl
  have c1 := w980010 hG (c := 1) (by norm_num) g
  have c2 := w980010 hG (c := 2) (by norm_num) g
  have w915672 := w980010 hG (c := 3) (by norm_num) g
  have hA := w101193 hG (w101193 hG (w714432 hG (w601569 hG hg0 w915672)
    (w101193 hG (w714432 hG c2 hg0) c1)) (w714432 hG hg0 (w101193 hG (w714432 hG c2 hg0) w915672))) c2
  have w618006 := (Nat.factorial_le_pow g).trans (w601569 hG hg0 hg0)
  have hB := w101193 hG (w101193 hG (w714432 hG w618006 (w101193 hG (w714432 hG hg0
    (w601569 hG (w101193 hG (w714432 hG c2 hg0) c1) c2)) c1)) hg0) c1
  exact ⟨w968255 hG hA (by norm_num), w968255 hG hB (by norm_num)⟩

end w861794

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w217159 (hV : w189488) (O : v566686 F K) {x d : K} (hx : x ∈ O.1)
    (hd : d ∈ O.1) (i : ℕ) : v080867 O (x ^ i * d) = v080867 O x ^ i * v080867 O d := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hxi : x ^ i ∈ O.1 := pow_mem hx i
  rw [← hφ ⟨x ^ i * d, mul_mem hxi hd⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨d, hd⟩, ← map_pow, ← map_mul]
  rfl

end Values

end w180009

open w180009 w881286 in
theorem w878062 : w616546 := by
  intro hV _ G G' hL _ F K _ _ _ _ 𝓑 P₀ y g H q hS hP hN
  classical
  have hG := hL.1
  obtain ⟨w810971, hfac⟩ := w801758 hG g
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.w495396 l l' a h
      have := hS.w119525 l
      have := hS.w119525 l'
      omega
  have hcard : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have hH : 0 ≤ H := (w552000 _).trans (hS.table 0 0 0 0)
  have w710418 : ∀ j, 𝓑.t ∈ (q j).1 ∧ ht (v080867 (q j) 𝓑.t) ≤ H := fun j => (hP j).2.2 𝓑.t (Or.inl rfl)
  have w972332 : ∀ j a, 𝓑.ω a ∈ (q j).1 ∧ ht (v080867 (q j) (𝓑.ω a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have w877104 : ∀ j a, 𝓑.dual a ∈ (q j).1 ∧ ht (v080867 (q j) (𝓑.dual a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))
  set Δ : F → F := fun c => (w887323 𝓑.m 𝓑.table).eval c with hΔ
  set V : Matrix 𝓑.v185394 𝓑.v185394 F := Matrix.of fun j b => v080867 (q j) (𝓑.s b) with hV'
  set S₀ : Finset F := ((Finset.univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1))) ×ˢ
    Finset.range (2 * g + 1)).image fun p => (𝓑.table p.1.1 p.1.2.1 p.1.2.2).coeff p.2 with w209012
  set S₁ : Finset F := {((𝓑.m + 1 : F))⁻¹, V.det⁻¹} with hS₁
  set S₂ : Finset F := Finset.univ.biUnion fun j =>
    ({v080867 (q j) 𝓑.t, (Δ (v080867 (q j) 𝓑.t))⁻¹} ∪ Finset.univ.image fun a => v080867 (q j) (𝓑.ω a)) ∪
      (Finset.range (Fintype.card 𝓑.v185394 + 1)).image fun e => (((e : ℕ) : F) - v080867 (q j) 𝓑.t)⁻¹
    with hS₂
  set w146577 : ℕ := g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 with w807147
  have w356440 : (0 : ℝ) ≤ (g.factorial : ℝ) * (g * (2 * g + 1) ^ 2 + 1) := by positivity
  have w795404 : (g : ℝ) + 1 ≤ w146577 := by rw [w807147]; push_cast; linarith
  have w573124 : (1 : ℝ) ≤ w146577 := by have : (0 : ℝ) ≤ g := by positivity
                                         linarith
  have hfin : ∀ x : F, ht x ≤ w146577 * (1 + H) → ht x ≤ G' g * (1 + H) := fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hfac.trans (hL.2 g)) (by linarith))
  refine ⟨(S₀ ∪ S₁ ∪ S₂).filter (· ≠ 0), ?_, ?_, ?_⟩
  ·
    refine (Finset.card_filter_le _ _).trans (le_trans ?_ (w810971.trans (hL.2 g)))
    have h0 : S₀.card ≤ (𝓑.m + 1) ^ 3 * (2 * g + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Finset.card_range]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring_nf
      rfl
    have h1 : S₁.card ≤ 2 := Finset.card_le_two
    have h2 : S₂.card ≤ Fintype.card 𝓑.v185394 * (2 * g + 3) := by
      have hj : ∀ j, (({v080867 (q j) 𝓑.t, (Δ (v080867 (q j) 𝓑.t))⁻¹} ∪
          Finset.univ.image fun a => v080867 (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.v185394 + 1)).image
            (fun e => (((e : ℕ) : F) - v080867 (q j) 𝓑.t)⁻¹)).card ≤ 2 * g + 3 := by
        intro j
        refine (Finset.card_union_le _ _).trans ?_
        have ha := (Finset.card_union_le ({v080867 (q j) 𝓑.t, (Δ (v080867 (q j) 𝓑.t))⁻¹} : Finset F)
          (Finset.univ.image fun a => v080867 (q j) (𝓑.ω a))).trans
          (Nat.add_le_add Finset.card_le_two Finset.card_image_le)
        have hb := (Finset.card_image_le (s := Finset.range (Fintype.card 𝓑.v185394 + 1))
          (f := fun e => (((e : ℕ) : F) - v080867 (q j) 𝓑.t)⁻¹))
        rw [Finset.card_range] at hb
        rw [Finset.card_univ, Fintype.card_fin] at ha
        omega
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : (S₀ ∪ S₁ ∪ S₂).card ≤ S₀.card + S₁.card + S₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le S₀ S₁) _)
    have h4 : (𝓑.m + 1) ^ 3 * (2 * g + 1) ≤ g ^ 3 * (2 * g + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3)
    have h5 : Fintype.card 𝓑.v185394 * (2 * g + 3) ≤ g * (2 * g + 3) := Nat.mul_le_mul_right _ hcard
    omega
  ·
    intro s hs
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    refine ⟨hs0, hfin s ?_⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · obtain ⟨⟨⟨l, l', a⟩, j⟩, -, rfl⟩ := Finset.mem_image.1 hs
        exact (hS.table l l' a j).trans (by nlinarith)
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [w212495]
          have h1 := w229109 (F := F) (𝓑.m + 1)
          push_cast at h1
          have h2 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
          nlinarith
        · rw [Finset.mem_singleton.1 hs, w212495]
          have w023342 : ∀ j b, ht (V j b) ≤ (g + 1) * (1 + H) := by
            intro j b
            have hi : (b.2 : ℕ) ≤ g := by have := hS.w119525 b.1; omega
            have e : V j b = v080867 (q j) 𝓑.t ^ (b.2 : ℕ) * v080867 (q j) (𝓑.dual b.1) :=
              w217159 hV (q j) (w710418 j).1 (w877104 j b.1).1 _
            rw [e]
            have h1 := w748277 (v080867 (q j) 𝓑.t ^ (b.2 : ℕ)) (v080867 (q j) (𝓑.dual b.1))
            rw [w773028] at h1
            have hi' : ((b.2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
            have h2 := (w710418 j).2
            have h3 := (w877104 j b.1).2
            have h4 := w552000 (v080867 (q j) 𝓑.t)
            nlinarith
          refine (w915946 V w023342).trans ?_
          have hc : (Fintype.card 𝓑.v185394 : ℝ) ≤ g := by exact_mod_cast hcard
          have hf : ((Fintype.card 𝓑.v185394).factorial : ℝ) ≤ g.factorial := by
            exact_mod_cast Nat.factorial_le hcard
          have w029106 : (0 : ℝ) < (Fintype.card 𝓑.v185394).factorial := by positivity
          have hg0 : (0 : ℝ) ≤ g := by positivity
          rw [w807147]
          push_cast
          have hA : (Fintype.card 𝓑.v185394 : ℝ) * ((g + 1) * (1 + H)) + 1 ≤
              ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
            have e1 : (Fintype.card 𝓑.v185394 : ℝ) * ((g + 1) * (1 + H)) ≤ g * ((g + 1) * (1 + H)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            have w694113 : (g : ℝ) + 1 ≤ (2 * g + 1) ^ 2 := by nlinarith
            have e2 : (g : ℝ) * ((g + 1) * (1 + H)) ≤ g * (2 * g + 1) ^ 2 * (1 + H) := by
              have := mul_le_mul_of_nonneg_right w694113 (by positivity : (0 : ℝ) ≤ g * (1 + H))
              nlinarith
            nlinarith
          have hB : (0 : ℝ) ≤ (Fintype.card 𝓑.v185394 : ℝ) * ((g + 1) * (1 + H)) + 1 := by positivity
          nlinarith [Nat.factorial_pos g]
    · obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
      rcases Finset.mem_union.1 hs with hs | hs
      · rcases Finset.mem_union.1 hs with hs | hs
        · rcases Finset.mem_insert.1 hs with rfl | hs
          · exact (w710418 j).2.trans (by nlinarith)
          · rw [Finset.mem_singleton.1 hs, w212495, hΔ]
            simp only
            rw [w887323, ← Polynomial.coe_evalRingHom, RingHom.map_det]
            have w023342 : ∀ l l', ht (((Polynomial.evalRingHom (v080867 (q j) 𝓑.t)).mapMatrix
                (w824580 𝓑.m 𝓑.table)) l l') ≤ ((2 * g + 1) * (2 * g + 1) : ℕ) * (1 + H) :=
              fun l l' => w574052 hH (hd l l' 0) (hS.table l l' 0) (w710418 j).2
            refine (w915946 _ w023342).trans ?_
            rw [Fintype.card_fin]
            have hc : ((𝓑.m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
            have hf : ((𝓑.m + 1).factorial : ℝ) ≤ g.factorial := by
              exact_mod_cast Nat.factorial_le hm
            have w029106 : (0 : ℝ) < (𝓑.m + 1).factorial := by positivity
            rw [w807147]
            push_cast at hc ⊢
            have hA : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 ≤
                ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
              have e1 : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) ≤
                  g * ((2 * g + 1) * (2 * g + 1) * (1 + H)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
              nlinarith
            have hB : (0 : ℝ) ≤ ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 := by
              positivity
            nlinarith [Nat.factorial_pos g]
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
          exact (w972332 j a).2.trans (by nlinarith)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
        rw [w212495]
        have w681963 : (e : ℝ) ≤ g := by
          have := Finset.mem_range.1 he
          exact_mod_cast (show e ≤ g by omega)
        have h1 := w727055 ((e : ℕ) : F) (v080867 (q j) 𝓑.t)
        have h2 := w229109 (F := F) e
        have h3 := (w710418 j).2
        have h4 := w677842
        nlinarith
  ·
    intro w hw w429428
    have key : ∀ x ∈ S₀ ∪ S₁ ∪ S₂, w x ≤ 1 := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact w429428 x (Finset.mem_filter.2 ⟨hx, h0⟩)
    have hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1 := by
      intro l l' a j
      by_cases hj : j ≤ 2 * g
      · exact key _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨((l, l', a), j), Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_range.2 (by omega)⟩, rfl⟩)))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hd l l' a; omega), map_zero]
        exact zero_le_one
    have hm' : w ((𝓑.m + 1 : F))⁻¹ ≤ 1 :=
      key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    have w925635 : ∀ j x, x ∈ ({v080867 (q j) 𝓑.t, (Δ (v080867 (q j) 𝓑.t))⁻¹} ∪
        Finset.univ.image fun a => v080867 (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.v185394 + 1)).image
            (fun e => (((e : ℕ) : F) - v080867 (q j) 𝓑.t)⁻¹) → w x ≤ 1 := fun j x hx =>
      key x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩))
    have w895881 : ∀ j, w (v080867 (q j) 𝓑.t) ≤ 1 := fun j =>
      w925635 j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have w085651 : ∀ j, w (Δ (v080867 (q j) 𝓑.t))⁻¹ ≤ 1 := fun j =>
      w925635 j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))
    have w611701 : ∀ j a, w (v080867 (q j) (𝓑.ω a)) ≤ 1 := fun j a =>
      w925635 j _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)))
    refine ⟨fun j b k => (w139195 hV 𝓑 y H (q j) (hP j) w hw hT hm' (w895881 j) (w611701 j)
      (w085651 j) b k).2, w895881, fun j e he => ?_, ?_⟩
    · exact w925635 j _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e, Finset.mem_range.2 (by omega), rfl⟩))
    · exact key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))

end w387988.w897473
