module
public import P.M26443
public import P.M51870
public import P.M97651
public import P.M25115
public import P.M60464
public import P.M88140
public import P.M33268

@[expose] public section

noncomputable section

open NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w314732

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem v495018 (q : ℚ) : (fun o => (q : F o)) ∈ w314732 F H := by
  have h1 := intCast_mem (w314732 F H) q.num
  have h2 := v400669 (_root_.natCast_mem (w314732 F H) q.den)
  convert (w314732 F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem w975931 {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ w314732 F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ w314732 F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert v495018 (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (w314732 F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (w314732 F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem w656005 (D : (w314732 F H)[X]) (N i : ℕ) :
    (fun o => (w038230 N (D.map (v080867 o))).coeff i) ∈ w314732 F H := by
  refine w819992 (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun w085426 => ⟨fun o => (D.coeff w085426.1).1 o * ((D.coeff w085426.2).1 o)⁻¹,
      (w314732 F H).mul_mem (D.coeff w085426.1).2 (v400669 (D.coeff w085426.2).2)⟩) fun o => ?_
  rw [w038230, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (v080867 o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (v080867 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem w252100 {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ w314732 F H) :
    (∀ j, (fun o => (w850227 r (B o)).coeff j) ∈ w314732 F H) ∧
      ∀ i, (fun o => w128588 r (B o) i) ∈ w314732 F H := by
  obtain ⟨p, a, hpa⟩ := w842553 r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert w975931 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert w975931 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end w314732

theorem w702079 {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v w573381 => ⟨fun k k' w058584 => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((w573381 _ _).2 w058584)
    have w112245 := h1 _ ((w573381 _ _).2 w058584.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm w112245 hle))
  · have w713276 : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (w573381 i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' w713276
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ w713276)).2
    have w415066 : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (w573381 _ _).2 (((w573381 _ _).1 hj').trans ((w573381 _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, w415066⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (w573381 _ _).1 hj

namespace w194980

variable {g d c : ℕ} {X : w194980 g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem w889952.w938620 (hg : 2 ≤ g) (h : X.w889952 e la G) :
    (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G)).Monic ∧
      (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : w788771 _ _ _ := h
  obtain ⟨-, w536209, w259668, -⟩ := hc.w284285.w772975 (h.v416253 hg) (h.w641877 hg) rfl
  exact ⟨w536209, w259668⟩

theorem w889952.w668421 (hg : 2 ≤ g) (h : X.w889952 e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = w128588 (2 * (8 * g - 8) ^ 2)
      (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G)) i) :
    w829881 (2 * (8 * g - 8) ^ 2).factorial
        (w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (w125730 (w816767 e la))
        (w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G)))) →
      ∀ P : v921748 X.v911682 X.L, P.1 (algebraMap X.K X.L (w125730 (w816767 e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.v911682 (a i)) → P.v121985 (t - algebraMap X.v911682 X.L (P.ev t)) = 1 := by
  have hc : w788771 _ _ _ := h
  have hp := hc.w284285
  rw [show w125730 (fun i => algebraMap X.K X.L (w816767 e la i)) = algebraMap X.K X.L (w125730 (w816767 e la))
      from (map_div₀ _ _ _).symm,
    show w949413 (fun i => algebraMap X.K X.L (w816767 e la i)) = algebraMap X.K X.L (w949413 (w816767 e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, w022361, w513159, hspec⟩ := hp.w772975 (h.v416253 hg) (h.w641877 hg) rfl
  refine ⟨w597581 w022361 w513159, fun t ht P hx ha' => ?_⟩
  have w875819 : (G.map (mapRingHom (algebraMap X.F X.v911682))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective), h.v416253 hg]
  have hae : aeval (algebraMap X.K X.L (w125730 (w816767 e la)))
      ((w850227 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G))).map
        (algebraMap X.F X.v911682)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.w164896 (a := fun i => algebraMap X.F X.v911682
    (w128588 (2 * (8 * g - 8) ^ 2) (w038230 (2 * (8 * g - 8) ^ 2) (w650994 (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [w875819] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end w194980

theorem w194980.w321396 {s : w119141} {d : ℕ} {X : w194980 s.σ.g d}
    {e : Fin (w738265 s.σ.g d) → X.K} (γ : s.σ.Γ → w566519 s.σ.g d) (w003287 : ∀ c, ∃ G, X.w889952 e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.w889952 e (γ s.σ.w827718) G₀) (h₁ : X.w889952 e (γ (s.σ.base 1)) G₁)
    (hcov : X.v665085 e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (w585416 : ∀ P : v921748 X.v911682 X.L,
      P.v121985 (algebraMap X.K X.L (w816767 e (γ s.σ.w827718) 0)) + X.w692453 P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (w107972 : ∀ i, ∃ k, a k = w128588 (2 * (8 * s.σ.g - 8) ^ 2)
      (w038230 (2 * (8 * s.σ.g - 8) ^ 2) (w650994 (8 * s.σ.g - 8) G₀)) i)
    (w365556 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.w985465 e (X.place l hl) (γ c) (γ c')) :
    ∃ C : w433795 γ X e, C.π = w850227 (2 * (8 * s.σ.g - 8) ^ 2)
      (w038230 (2 * (8 * s.σ.g - 8) ^ 2) (w650994 (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using w003287
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).w342427.v633342 h₀.w342427
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).w342427.v633342 h₁.w342427
  obtain ⟨w295639, w751357⟩ := h₀.w668421 s.σ.two_le w107972
  refine ⟨⟨G, w850227 (2 * (8 * s.σ.g - 8) ^ 2)
      (w038230 (2 * (8 * s.σ.g - 8) ^ 2) (w650994 (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.w827718, s.σ.w827718) else
      ((w365556 l hl).choose, (w365556 l hl).choose_spec.choose), hG, ?_, w585416, ?_, hr, ha, w751357, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact w295639
  · simp only [hl, ↓reduceDIte]
    exact (w365556 l hl).choose_spec.choose_spec

end w439130.w250134
