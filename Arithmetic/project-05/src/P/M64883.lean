module
public import P.M72428

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial IntermediateField

namespace w003757

def w621050 (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def w353694 (b : ℕ) : ℕ :=
  2 * (b + (w621050 b + (w621050 b + (b * 2 + (b * b + (1 + (w621050 b + 1) ^ b * 3))))))

def w579509 (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem w381429 {d b : ℕ} (h : d ≤ b) : Fintype.card (v719381 d) ≤ w621050 b := by
  have inj : Function.Injective fun a : v719381 d => (a.perm, a.coord, a.start, a.w236555, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, w621050]
  have hf := Nat.factorial_le h
  gcongr

theorem w310576 {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (w747716 d s S) ≤ w353694 b := by
  have hc := w381429 hd
  have hS : Fintype.card S ≤ (w621050 b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, w353694]
  gcongr

theorem w471977 (hH : w287648) {X a b s : ℕ} {K : w246491 s} {f : K} (hX : 2 ≤ X) (h : w046834 X a f)
    (hab : a ≤ b) : w046834 X b f := by
  obtain ⟨y, z, hy, hz, w419095, sz, w333658, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 w419095 hab, (hH s X a b z z hX).1 sz hab, w333658, e⟩

theorem w339321 {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem w490784 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : w647568 X b s d t c) :
    𝔽.w579535 ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : w658516 s => (y : w384117 s)) 𝔽.hζ.2.1
  simpa [w647568.w579535] using e

theorem w745443 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : w647568 X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = w577011 (w947883 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (w947883 𝔽.Θ) (w384117 s)).injective ?_⟩
  have hc : (fun i => algebraMap (w947883 𝔽.Θ) (w384117 s) (𝔽.conj i)) =
      fun i => (𝔽.y i : w384117 s) / 𝔽.g₀ := by
    funext i
    rw [w647568.conj, map_div₀, map_intCast]
    rfl
  rw [w339321, hc, hP, w577011, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end w003757
open w003757

def w547656 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  w579509 G (w579509 G (w579509 G (w579509 G (w579509 G b))) + w353694 b) + (G b + b).factorial

theorem w736907 {G G' : ℕ → ℕ} (hH : w287648) (hS : w689631) (hF : w797187 G)
    (hD : w352716) (hT : w591980 G) (hR : w971394 G) (hV : w552547 G) (hA : w675444 G) (hM : w893781)
    (hP : w072139) (hQ : w405337) (hG : ∀ b, w547656 G b ≤ G' b) : w344966 G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have w718680 : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (w932981 s) (w947883 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (w947883 𝔽.Θ)
  have hn := hG b
  rw [w547656] at hn
  generalize e₁ : w579509 G b = b₁ at hn
  generalize e₂ : w579509 G b₁ = b₂ at hn
  generalize e₃ : w579509 G b₂ = b₃ at hn
  generalize e₄ : w579509 G b₃ + w353694 b = b₄ at hn
  rw [w579509] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → v489348 X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, w432456, w557112, w107963, w491845⟩ := hT X b₂ s (v719381 d) 𝔽.Θ 𝒟
    (w342508 𝔽.w579535 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => w471977 hH hX (values a).1 (by omega)
  let 𝒯 : w295194 𝒟 (w342508 𝔽.w579535 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, w432456, w557112, w107963, w491845⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (w747716 d s S) 𝔽.Θ 𝒯.v220501 hX (by omega)
    ((w310576 hdb w718680 S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => w471977 hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.v812463 R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, w765667, w063158⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.w579535 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.v812463 𝔽 S
    𝒯.v220501 R 𝓜 hd (by omega) w063158 w765667 hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (w947883 𝔽.Θ) 𝒟 𝔽.w579535 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.v812463 ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (w490784 𝔽) hprim (w745443 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.v812463 ϑ (w132744 i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H w713276 => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H w713276
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun w063158.index.1 β) a]
    exact hfr a
  · rw [congrFun w063158.index.2 β]
    exact hph

theorem w918186 : w432925 := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨w547656 G, fun _ _ hG => w736907 hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end w439130.w966260.w930355
