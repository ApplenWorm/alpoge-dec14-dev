module
public import P.M84485
public import P.M24525
public import P.M54223
public import P.M59774
public import P.M94320
public import P.M00555
import P.M32131

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w019993 {G : ℕ → ℕ} (hG : w767388 G) {b x : ℕ} (hx : x ≤ w126701^[2] G (G^[35] b)) :
    x ≤ w126701^[6] G b := by
  have h₁ : G^[35] b ≤ (w126701^[2] G)^[1] b :=
    hG.w775925 (k := 1) (hG.w033403 (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (w126701^[2] G)^[2] b := hG.w970934 (k := 2) le_rfl (hx.trans ((hG.w812168 2).1 h₁))
  exact hG.w775925 (hG.w219179 (n := 2) (by norm_num) h₂) (by norm_num)

private theorem w867878 {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ w314732 (fun _ : Unit => F) (fun _ => J) :=
  w314732.v674953.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem w194980.w564025 {G : ℕ → ℕ} (hG : w767388 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : w194980 g d} {J B : ℝ} {e : Fin (w738265 g d) → X.K} (hX : X.w848576 (w256659 g))
    (w513829 : X.size ≤ J) (he : X.v162710 J e)
    (h : ∀ s : w119141, s.w026923 → s.w841495 (w126701^[6] G b) → ∀ V : w936449 s d Unit,
      V.w841495 (w126701^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).v377743 B) :
    X.v377743 B := by
  classical
  have hcov : ∃ (la la' : w566519 g d) (E₀ E₁ : X.F[X][Y]), X.w889952 e la E₀ ∧ X.w889952 e la' E₁ ∧
      X.v665085 e la la' E₀ E₁ ∧
      ∀ P : v921748 X.v911682 X.L, P.v121985 (algebraMap X.K X.L (w816767 e la 0)) + X.w692453 P ≤ 1 :=
    w194980.w549987 hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, w636585, w371426, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ w566519 g d → w566519 g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.w889952 e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.w889952 e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, w636585⟩
      · exact ⟨_, w371426⟩
    · by_cases hga : ∃ E, X.w889952 e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, w636585⟩ : ∃ E, X.w889952 e la E)
  let w479701 : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (w128588 (2 * (8 * g - 8) ^ 2)
      (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, w623877⟩ := w702079 fun i j => w479701 i = w479701 j
  obtain ⟨hinj, w264725⟩ := w623877 X.F w479701 fun _ _ => Iff.rfl
  have w367731 : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := w264725 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := w264725 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun w058584 => by
      rw [w058584, hk₁] at hk₀
      simp [w479701] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := w462098 hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.v904578 (hG.v764192 (x := 2) (i := 2) (by norm_num))
      (hG.v049081 hn (hG.v764192 (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.v707039 hsq (hG.v764192 (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ w566519 g d) ≤ G^[9] b :=
    hG.w311220 (hG.w623132 (hG.v764192 (x := 2) (i := 6) (by norm_num))) (w182919 hG hg₀ hd₀)
  obtain ⟨w380327, _, wt, w123263, sec, w778034, inf, w569330, β, basis, w028586, w795875, w675720, w559697, hsize⟩ :=
    w863692 hG (i := 9) hg (Fin 2 ⊕ w566519 g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.v435866 hsq) (by omega))
  let s : w119141 := ⟨⟨g, hg, Fin 2 ⊕ w566519 g d, Sum.inl, w380327, wt, w123263, sec, w778034, inf, w569330⟩, β, basis,
    w028586⟩
  have hsize' : s.w841495 (w126701^[6] G b) :=
    hsize.mono (hG.w775925 (k := 1) (hG.w033403 (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, w029070, w775492⟩ : ∃ C : w433795 (s := s) γ X e,
      C.π = w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) E₀)) ∧
        C.a = fun k => w479701 (first (Fin.cast w795875 k)) := by
    refine w194980.w321396 (s := s) γ hγ w636585 w371426 hC hS w675720 (w795875 ▸ w367731)
      (hinj.comp (Fin.cast_injective w795875)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := w264725 (Fin.castAdd 2 i)
      refine ⟨Fin.cast w795875.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := w194980.w446726 hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have w829438 : (w438057 X.F J).w284285.size E₀ ≤ G^[5 + 30] b :=
    w194980.w889952.w344551 hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (w887445 hG hg₀)
      he.tov047965 w636585
  obtain ⟨hπ, w107972⟩ := w414787 (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) w829438
  let V : w936449 s d Unit :=
    { w623496 := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => w513829
      admissible := fun _ => he
      w949280 := fun _ => w867878 J _
      w070338 := fun _ => w867878 J _ }
  have hV : V.w841495 (w126701^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (w438057 X.F J).v185148.size C.π ≤ _
      rw [w029070]
      exact w019993 hG hπ
    · show (w438057 X.F J).size (C.a k) ≤ _
      rw [w775492]
      show (w438057 X.F J).size (w479701 (first (Fin.cast w795875 k))) ≤ _
      generalize first (Fin.cast w795875 k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [w479701, Fin.append_left]
        exact w019993 hG (w107972 i)
      · have h0 : (w438057 X.F J).size (w479701 (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [w479701]
          · simp [w479701]
        exact hG.w150563 6 h0
  exact h s w559697 hsize' V hV rfl rfl

end w439130.w250134
