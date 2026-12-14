import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w092160

theorem w802239 : w875373 (0 : Γ) = 0 := by simp [w875373]

theorem w127348 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [w875373]

theorem w291038 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w127348]; simp

theorem w295601 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w127348, w127348, w127348, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem w234412 (x : Γ) : w875373 x⁻¹ = -w875373 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w802239]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, w127348, w127348, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem w516006 {x y : Γ} (hx : 0 ≤ w875373 x) (hy : 0 ≤ w875373 y) : 0 ≤ w875373 (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [w802239]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [w802239]
  rw [w295601 _ _ h1 h2]; omega

theorem w915578 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [w802239]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [w802239]
  rw [w295601 _ _ h1 h2]; omega

theorem w957182 {x y : Γ} (hx : 0 ≤ w875373 x) (hy : w875373 y = 0) : 0 ≤ w875373 (x / y) := by
  rw [div_eq_mul_inv]; exact w516006 hx (by rw [w234412, hy]; simp)

theorem w983635 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact w915578 hx (by rw [w234412, hy]; simp)

theorem w534064 {x : Γ} (hx : 0 ≤ w875373 x) (n : ℕ) : 0 ≤ w875373 (x ^ n) := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ]; exact w516006 ih hx

theorem w467754 {x : Γ} (hx : w875373 x = 0) (n : ℕ) : w875373 (x ^ n) = 0 := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ]; exact w915578 ih hx

theorem w035416 {x y : Γ} (hx : 0 ≤ w875373 x) (hy : 0 ≤ w875373 y) : 0 ≤ w875373 (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w655124 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w095520 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ w875373 (f i)) :
    0 ≤ w875373 (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ w875373 γ) (by show 0 ≤ w875373 0; rw [w802239])
    (fun _ h1 _ h2 => w035416 h1 h2) (fun i _ => h i)

theorem w342145 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, w875373 (f i) = 0) :
    w875373 (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => w875373 γ = 0) (by show w875373 0 = 0; rw [w802239])
    (fun _ h1 _ h2 => w655124 h1 h2) (fun i _ => h i)

theorem w752171 {x : Γ} (h : w875373 x = 0) : 0 ≤ w875373 x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem w342495 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem w340419 {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem w247233 {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact w342495 hx (w340419 hy)

theorem w375990 {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem w636853 {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem w323805 (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem w773510 : U R (2 : F) := by
  have := w323805 (R := R) (2 : K); rwa [map_ofNat] at this

theorem w621850 : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem w331232 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem w983902 {x : F} (hx : U R x) : x ∈ R := hx.1

theorem w835024 (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem w518373 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : v132842 D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem w183991 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : m768693 D δ b k ∈ R := by
  unfold m768693 v015178
  refine mul_mem w621850 (w835024 _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem w936673 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (v641011 b)) : w163276 D δ b ∈ R := by
  unfold w163276 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, w331232, w518373, hD, hδ, w983902, w342495, w247233, w375990, w773510]

theorem w961694 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : w104755 D δ b ∈ R := by
  unfold w104755
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, m768693 D δ b k ∈ R := w183991 D δ hD hδ hm
  have w618899 : ∀ i j, v132842 D b i j ∈ R := w518373 D hD hm
  apply_rules (maxDepth := 400) [hmi, w618899, mul_mem, add_mem, pow_mem, w331232, w375990]

theorem w918842 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : w409785 D δ b ∈ R := by
  unfold w409785 v641011
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, m768693 D δ b k ∈ R := w183991 D δ hD hδ hm
  have w618899 : ∀ i j, v132842 D b i j ∈ R := w518373 D hD hm
  apply_rules (maxDepth := 400) [hmi, w618899, mul_mem, add_mem, sub_mem, pow_mem, w331232, w375990]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g))

theorem w303789 : U R (4 : F) := by
  have := w323805 (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem w163852 {g : F} (hg : U R g) : w875373 (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, w234412] at h2
  omega

theorem w474026 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : w875373 (n746359 w b) = 0 :=
  w342145 _ _ fun i => w163852 w hw (hb i)

theorem w329872 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : w875373 (e721402 w b) = 0 :=
  w983635 (w655124 (w163852 w hw (hb 0)) (w163852 w hw (hb 1))) (w474026 w hw hb)

theorem w992558 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (v641011 b)) : w875373 (o097893 w b) = 0 :=
  w983635 (w163852 w hw hbe) (w467754 (w474026 w hw hb) 8)

include hD

theorem w632142 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (f670928 D w b) :=
  w957182 (w095520 _ _ fun _ => hw _ (w518373 D hD (fun i => (hb i).1) _ _)) (w467754 (w474026 w hw hb) 2)

theorem w614872 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (o153732 D w b) :=
  w957182 (w035416 (hw _ (w518373 D hD (fun i => (hb i).1) _ _))
    (hw _ (w518373 D hD (fun i => (hb i).1) _ _))) (w467754 (w474026 w hw hb) 2)

theorem w591645 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (w153357 D w b) :=
  w957182 (hw _ (w518373 D hD (fun i => (hb i).1) _ _)) (w467754 (w474026 w hw hb) 2)

include hδ

theorem w932179 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ w875373 (w544947 D w δ b k) :=
  w957182 (hw _ (w183991 D δ hD hδ (fun i => (hb i).1) k)) (w467754 (w474026 w hw hb) 3)

theorem w538405 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (w874362 D w δ b) :=
  w095520 _ _ fun k => w932179 D δ w hD hδ hw hb k

theorem w599451 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (v641011 b)) :
    0 ≤ w875373 (w211410 D w δ b) := by
  unfold w211410 p531163
  have hn := w614872 D w hD hw hb
  have he := w632142 D w hD hw hb
  have hm := w329872 w hw hb
  have hnb := w992558 w hw hb hbe
  refine w035416 (w035416 (w534064 (w516006 hn he) 2) (w957182 (w516006 (w534064 he 4) (w534064 (w752171 hnb) 2))
    (w915578 (w467754 hm 4) (w655124 hnb (w915578 (w163852 w hw w303789) (w467754 hm 8)))))) ?_
  split_ifs
  · exact w534064 (hw _ (w936673 D δ hD hδ hb hbe)) 2
  · rw [w802239]

theorem w179481 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (w743370 D w δ b) := by
  unfold w743370
  refine w516006 (w752171 (w474026 w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (w961694 D δ hD hδ hb)
  · exact hw _ (w918842 D δ hD hδ hb)
  · exact hw _ (w918842 D δ hD hδ hb')

omit hD hδ hw in
theorem w552552 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (w021641 k b i) := by
  fin_cases k <;> fin_cases i <;> simp [w021641, w023256] <;> exact hb _

theorem w467122 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (w130820 D w δ b) :=
  w095520 _ _ fun k => w179481 D δ w hD hδ hw (w552552 hb k)

theorem w840062 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ w875373 (w359541 D w δ b) := by
  unfold w359541
  split_ifs
  · exact w516006 (w614872 D w hD hw hb) (w632142 D w hD hw hb)
  · exact w467122 D δ w hD hδ hw hb

end val

section w961102
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem w191760 {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (v157470 a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256] <;>
    first | exact ha _ | exact w342495 hζ (ha _)

theorem w453692 (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ v929462 D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (v641011 (v157470 a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [v157470, v992182, w002935, w023256, v641011, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end w961102

end w092160

theorem w092160 : w825791 := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB w559697
  obtain ⟨R, w544230, hR⟩ := w559697
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ w875373 (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ v929462 D a, w092160.U R g := fun g hg => w544230 g (hB hg)
  have ha : ∀ i, w092160.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : w092160.U R (algebraMap K F z) := w092160.w323805 z
  have w321604 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := w092160.w191760 ha hζ
  have hcb := w092160.w453692 D hA w321604
  refine ⟨?_, ?_, fun g hg => w092160.w163852 (S.w d) hw (hA g hg)⟩
  · unfold w486531
    split_ifs with h1 h2
    · exact w092160.w599451 D _ _ hD hδ hw (hc _) (hcb _)
    · exact w092160.w534064 (w092160.w035416
        (w092160.w516006 (w092160.w591645 D _ hD hw (hc _))
          (w092160.w632142 D _ hD hw ha))
        (w092160.w534064 (w092160.w932179 D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact w092160.w534064 (w092160.w035416 (w092160.w632142 D _ hD hw ha)
        (w092160.w538405 D _ _ hD hδ hw ha)) 4
  · unfold v676901
    split_ifs with h1 h2
    · exact w092160.w840062 D _ _ hD hδ hw (hc _)
    · exact w092160.w467122 D _ _ hD hδ hw (hc _)
    · exact w092160.w467122 D _ _ hD hδ hw ha

end w439130.w376741
