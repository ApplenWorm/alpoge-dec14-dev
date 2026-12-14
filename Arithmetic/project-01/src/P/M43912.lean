import P.M96953
import P.M16901
import P.M88529
set_option autoImplicit false

namespace w624930
open w740347 MvPolynomial IntermediateField Filter w955610 E291425 ENNReal Matrix
noncomputable section
theorem v156560 {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι w687479) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, v818239 (fun j => aeval z (a j)) ≤ d * v818239 z + C := by
  by_contra! q
  have σ : w816080 := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := w740347.w886707.w998513 z
  have e' := eventually_all.2 fun j => w740347.w886707.w385375 (MvPolynomial.map (algebraMap w687479 σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.w704601 _) w
  obtain ⟨C, hC⟩ := σ.w634901 (fun j => aeval w (MvPolynomial.map (algebraMap w687479 σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, w560602⟩ := (e.and (e'.and (σ.w647756.and (σ.w578772.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, w980487] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (w663510 _)) w560602)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := w740347.w886707.v570682 O ((h j).map (algebraMap w687479 σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, w560602⟩ := (e.and (e'.and (hC.and (σ.w578772.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl w560602))
theorem w943200.smul {ι : Type} [Fintype ι] {g : (ι → w687479) → ι → w687479} {δ k : ℕ} (hg : ∀ (c : w687479) y, g (c • y) = c ^ δ • g y) {c : w687479}
    (c0 : c ≠ 0) {z : ι → w687479} : w943200 v818239 g δ (1 * (k + 1)) z → w943200 v818239 g δ k (c • z) :=
  w943200.map w663510 (Z := fun v w => ∃ c : w687479, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, w148100 v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
structure v930451 (σ : w816080) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → w387038 M w687479
  w691645 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → w387038 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (w387038 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ w001567 σ.Q x → v987712 F x = 0 → x = 0
variable {σ : w816080}
def v930451.P (D : v930451 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ w001567 σ.Q x ∧ (∀ j, w816339 (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, w943200 v818239 (v987712 (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure w704127 (σ : w816080) extends v930451 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (w387038 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  w006465 : ∀ x ∈ tov930451.P, ∃ c : σ.Q, c • v987712 F x ∈ tov930451.P
  dense : ∀ (G : w387038 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ tov930451.P, eval x G ≠ 0
def w704127.w254213 (D : w704127 σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  w001567 σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ w874281 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure w161820 (σ : w816080) extends w704127 σ where
  w619158 : tow704127.w254213
  frame : 1 ∈ tov930451.P ∧ ∀ j, Pi.single j 1 ∈ tov930451.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ tov930451.P ∧ y i 0 = 1
  one : σ.w868153 y.uncurry = 1
  w309973 : w673381 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev w161820.E (D : w161820 σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev w161820.J (D : w161820 σ) : Ideal (w387038 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def w883958 : Prop := ¬ v721114 → ∃ σ, Nonempty (w704127 σ)
def w876214 : Prop := ∀ σ, w704127 σ → ∃ D : w704127 σ, D.w254213
def w296086 : Prop := ∀ σ (D : v930451 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → w816339 c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, w673381 E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → w387038 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def w846000 : Prop := ∀ σ (D : w704127 σ), D.w254213 → ∃ σ', Nonempty (w161820 σ')
def w231710 : Prop := ∀ σ (D : w161820 σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.w868153 x ≤ C
def w645496 : Prop := ∀ σ (D : w161820 σ), ∃ (A : v393366 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → v658437 D.J D.κ x → σ.w868153 (C *ᵥ w401430 (A.P a) x) ≤ C₀
def w773204 : Prop := w296086 → w231710 → w760416 → w025473 → w884680 → w645496
def w954241 : Prop := ∀ σ (D : w161820 σ), ∃ (A : v393366 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : w387038 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, v987712 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.w868153 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def w133676 : Prop := w296086 → w404137 → w222084 → w645496 → w954241
def w793860 : Prop := w296086 → w775187 → w231710 → w954241 → ∀ σ, IsEmpty (w161820 σ)

theorem w069828 (red : w883958) (w225675 : w876214) (w457624 : w296086) (sat : w404137) (w309973 : w775187) (w676138 : w846000) (hb : w231710) (w600593 : w760416) (loc : w025473) (w301740 : w884680)
    (w042049 : w773204) (det : w222084) (cr : w133676) (en : w793860) : v721114 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := w225675 σ D
  obtain ⟨σ, ⟨G⟩⟩ := w676138 σ D c
  exact (en w457624 w309973 hb (cr w457624 sat det (w042049 w457624 hb w600593 loc w301740)) σ).false G

end
end w624930
