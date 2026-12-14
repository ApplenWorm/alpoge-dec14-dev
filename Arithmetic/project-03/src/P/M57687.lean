module
public import P.M69675
public import P.M19469

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w939290

open MvPolynomial Matrix w439130.V.w618655

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def w985147 {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {τ : Type} [DecidableEq τ]

def w824052 (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem w796005 {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (w985147 x v) (w824052 𝓗 a t e e') = 𝓗.v137121 x a (v t) e e' := by
  simp [w824052, w303889.v137121, w985147, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (w719490 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def w811814 (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := w824052 𝓗 a₀ q.1 (E₀ j) q.2

def w393044 (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def w170175 : MvPolynomial (Base 𝒞 τ) ℤ := (w207319 (w811814 𝓗 a₀ E₀) col σ).det

def w078823 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (w428683 (w811814 𝓗 a₀ E₀) col σ) (fun i => w393044 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev v262029 (𝓗 : w303889 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def w388306 : v262029 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => w428683 (w811814 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * w078823 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def w760308 : v262029 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => w170175 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => w170175 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (w719490 c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def w290977 {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ v262029 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (w388306 𝓗 a₀ E₀ col σ j) / aeval w₀ (w760308 𝓗 a₀ E₀ col σ T w719490 α f j)

theorem w762380 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (w428683 (w811814 𝓗 a₀ E₀) col σ i j) =
      w428683 (fun j q => aeval w₀ (w811814 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using w344536 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (w811814 𝓗 a₀ E₀)
    col σ i j

theorem w409099 {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (w170175 𝓗 a₀ E₀ col σ) = (w207319 (fun j q => aeval w₀ (w811814 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [w170175]
  simpa using w787321 (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (w811814 𝓗 a₀ E₀)
    col σ

def w223371 (E : w198150) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (w107538 : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (w719490 : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.v606273 w) (w313712 : w (.inl a₀) = 1) (w559697 : ∀ t, w (.inl (T t)) = E.y t)
    (w637352 : ∀ t t', w107538 t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (w985147 w fun t l => w107538 t (w l)) (w170175 𝓗 a₀ E₀ col σ) ≠ 0)
    (w441061 : ∀ i q, ∑ j, aeval (w985147 w fun t l => w107538 t (w l)) (w428683 (w811814 𝓗 a₀ E₀) col σ i j) *
      aeval (w985147 w fun t l => w107538 t (w l)) (w811814 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (w719490 c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (w719490 c)) ≠ 0) :
    w388543 𝓗 σ (w290977 𝓗 a₀ E₀ col σ T w719490 α f (w985147 w fun t l => w107538 t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, w525373 _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (w985147 w fun s l => w107538 s (w l)) 1 / aeval (w985147 w fun s l => w107538 s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, w107538 t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := w439130.V.v878938.v249888.w936188 (w107538 t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨w719490 c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact w559697 t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (w985147 w fun s l => w107538 s (w l)) 1 / aeval (w985147 w fun s l => w107538 s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (w719490 c))) = _
      have hF : ((w985147 w fun s l => w107538 s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact w559697 t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (w719490 c)) * w107538 t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (w719490 c)) = 0
      have h := w439130.V.v878938.v249888.w936188 (w107538 t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (w719490 c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, w637352, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, w313712, fun i t e => ?_⟩
    show ∑ j, aeval (w985147 w fun s l => w107538 s (w l)) (w428683 (w811814 𝓗 a₀ E₀) col σ i j) / aeval (w985147 w fun s l => w107538 s (w l)) (w170175 𝓗 a₀ E₀ col σ) *
      𝓗.v137121 w a₀ (fun l => w107538 t (w l)) (E₀ j) e = 0
    have w286148 : ∀ j, 𝓗.v137121 w a₀ (fun l => w107538 t (w l)) (E₀ j) e = aeval (w985147 w fun s l => w107538 s (w l)) (w811814 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (w796005 𝓗 w (fun s l => w107538 s (w l)) a₀ t (E₀ j) e).symm
    simp only [w286148, div_mul_eq_mul_div, ← Finset.sum_div, w441061, zero_div]
  split i i' := by
    show aeval (w985147 w fun s l => w107538 s (w l)) (w428683 (w811814 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (w985147 w fun s l => w107538 s (w l)) (w170175 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [w428683, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [w170175] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (w985147 w fun s l => w107538 s (w l)) (rename Sum.inl (𝓗.D E₀) * w078823 𝓗 a₀ E₀ col σ I) /
      aeval (w985147 w fun s l => w107538 s (w l)) (w170175 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (w985147 w fun s l => w107538 s (w l))
        (w428683 (w811814 𝓗 a₀ E₀) col σ i j) / aeval (w985147 w fun s l => w107538 s (w l)) (w170175 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.v412643 w E₀ (I i) j) a (σ b)).det
    have w106157 : aeval (w985147 w fun s l => w107538 s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (w985147 w fun s l => w107538 s (w l)) (w078823 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (w985147 w fun s l => w107538 s (w l)) (w428683 (w811814 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.v412643 w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (w985147 w fun s l => w107538 s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (w428683 (w811814 𝓗 a₀ E₀) col σ)
          (fun i => w393044 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [w078823, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, w393044,
          w303889.v412643, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, w106157, hN, ← w363007 σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (w985147 w fun s l => w107538 s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (w985147 w fun s l => w107538 s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end w439130.w611278.w960669.w939290
