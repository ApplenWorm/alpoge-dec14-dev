import P.M83141
import P.M46570
import P.M68857

namespace w595962

open w242173.K Matrix Complex w439130.w611278 MvPolynomial MeasureTheory

variable {g M : ℕ}

theorem w697781 (hL : w493923 g ≤ M) (h₂ : Even M) :
    w070969 g M (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) :=
  fun _ h => w412437 hL h₂ h

theorem w981283 (hM : 0 < M) (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) :
    ∃ δ, w837310 g M hM δ := by
  obtain ⟨δ, h⟩ := w477567 hM hL h₄
  refine ⟨δ, fun τ hτ L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a => ?_⟩
  exact h τ hτ L i y hy F ρ hρ L'' K'' a (fun j => w587932 hM ρ (a j)) fun _ => rfl

section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {s : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : w935068 g M ≃ w935068 g M} {ε : w935068 g M → ℂ}
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

private theorem w789811 (h : w137641 τ) (P : MvPolynomial (w935068 g M) L) :
    Differentiable ℂ (w029429 s τ σ ε P) := by
  unfold w029429
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
  | mul_X P c hP =>
    simpa only [eval₂_mul, eval₂_X] using hP.fun_mul ((w093723 h (σ c)).const_mul (ε c))

private theorem v421055 (ker : RingHom.ker ρ = w669031 L s τ M σ ε)
    (P : MvPolynomial (w935068 g M) L) : ρ P = 0 ↔ w029429 s τ σ ε P = 0 := by
  rw [← RingHom.mem_ker, ker, w669031, RingHom.mem_ker]
  refine Eq.congr_left (funext fun z => ?_)
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem w855894 (h : w137641 τ) (ker : RingHom.ker ρ = w669031 L s τ M σ ε)
    {o : w935068 g M} (ho : ρ (X o) ≠ 0) (c : w935068 g M) : ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧
      ∀ z ∉ Z, ε o * w304546 M τ z (σ o) ≠ 0 → w692027 s τ σ ε ρ (ρ (X c) / ρ (X o)) z =
        ε c * w304546 M τ z (σ c) / (ε o * w304546 M τ z (σ o)) := by
  have e : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X o) = ρ PQ.1 / ρ PQ.2 := ⟨(X c, X o), ho, rfl⟩
  obtain ⟨p, q⟩ := e.choose_spec
  refine ⟨_, w939920 (w789811 h e.choose.2) (mt (v421055 ker _).2 p),
    fun z hz n => ?_⟩
  have := congrFun ((v421055 ker (e.choose.1 * X o - X c * e.choose.2)).1 (by
    rw [map_sub, map_mul, map_mul, (div_eq_div_iff ho p).1 q, sub_self])) z
  rw [w692027, dite_eq_left e, div_eq_div_iff hz n, ← sub_eq_zero]
  simpa only [w029429, eval₂_sub, eval₂_mul, eval₂_X, Pi.zero_apply] using this

end

theorem w685488 (hM : 0 < M) (h₂ : Even M) : w089519 g M hM := by
  intro _ _ L _ _ _ _ _ F _ _ ρ _ s τ σ ε hτ hε ker
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  obtain ⟨Z, w512847, ne, sep⟩ := w107362 hτ hM.ne' h₂ (σ (w450659 hM))
  have ho : ρ (X (w450659 hM)) ≠ 0 := fun e => w971154 hτ (σ (w450659 hM))
    (funext fun z => by simpa [w029429, ε₀] using congrFun ((v421055 ker _).1 e) z)
  choose W hW k using w855894 hτ ker ho
  refine ⟨Z ∪ ⋃ c, W c, measure_union_null w512847 (measure_iUnion_null hW), ?_⟩
  rintro z ⟨⟨p, q, b, e⟩, m⟩ z' ⟨⟨p', q', b', e'⟩, m'⟩ o
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m m'
  obtain ⟨c, hc⟩ := sep p q p' q' b b' z m.1 z' m'.1 e e' o
  obtain ⟨c, rfl⟩ := σ.surjective c
  refine ⟨c, fun f => hc ?_⟩
  rw [k c z (m.2 c) (mul_ne_zero (ε₀ _) (ne z m.1)), k c z' (m'.2 c) (mul_ne_zero (ε₀ _) (ne z' m'.1)),
    mul_div_mul_comm, mul_div_mul_comm] at f
  exact mul_left_cancel₀ (div_ne_zero (ε₀ _) (ε₀ _)) f

theorem w819526 (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (δ : ℕ) (b₀ : ℝ), 0 < b₀ ∧
    w070969 g M b₀ ∧ w837310 g M hM δ ∧ w089519 g M hM := by
  refine ⟨4 * w493923 g, by unfold w493923; positivity, fun M hM hd => ?_⟩
  have hL : w493923 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  obtain ⟨δ, h⟩ := w981283 hM hL h₄
  exact ⟨δ, _, by positivity, w697781 hL h₂, h, w685488 hM h₂⟩

end w595962
