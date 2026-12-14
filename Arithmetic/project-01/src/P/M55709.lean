module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private lemma w537326 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M) ℂ) :
    P ∈ w669031 ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * w304546 M τ z (σ c)) P = 0 := by
  rw [w669031, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * w304546 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * w304546 M τ z (σ c)) P) z =
        eval (fun c => ε c * w304546 M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma w873136 (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (w935068 g M) ℂ) :
    P ∈ w669031 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => w304546 M τ z c) P = 0 := by
  rw [w537326]
  simp only [one_mul, Equiv.refl_apply]

private lemma w892471 (φ : ℂ →+* ℂ) (x : w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem w159299 : w101890 := by
  intro hhom hprime w450238 w166875 w557129 g M hM hg hM2 w751895 w423081 φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', w532567, w167635⟩ := w423081 φ k hk hφ σ hσ τ hτ
  set ε : w935068 g M → ℂ := w566588 M k
  have w327581 : ∀ P : MvPolynomial (w935068 g M) ℂ,
      (∀ z, eval (fun c => ε c * w304546 M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => w304546 M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', w505982⟩ := w167635 z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← w505982] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => w304546 M τ z c) P) = 0 := by
      rw [w892471]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', w532567, fun P => ⟨?_, w327581 P⟩⟩
  set I := w669031 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := w669031 ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have w437163 : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, w873136]
      apply w327581
      rw [w437163]
      exact (w537326 τ' σ ε Q).1 hQ
    rw [← w437163]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have w271607 : J.IsPrime := hprime g M τ' σ ε hτ'
  have w363283 : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (w935068 g M) φ) (I := I)
    exact this
  have hind := w557129 (w935068 g M) φ I (g + 1)
    (w450238 g M τ (Equiv.refl _) (fun _ => 1) hg hM2 w751895 hτ (fun _ => one_ne_zero)).1
  have hnot := (w450238 g M τ' σ ε hg hM2 w751895 hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    w166875 (w935068 g M) J _ (g + 1) w271607 w363283 hJI hind hnot
  intro hP
  have w903072 : P ∈ I := by
    rw [hI, w873136]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ w903072
  exact (w537326 τ' σ ε _).1 hPJ

end w439130.w611278
